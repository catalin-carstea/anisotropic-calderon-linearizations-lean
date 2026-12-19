module
public import Proof.LocalCalderon.CollarF2CutoffJets
import Proof.LocalCalderon.CollarF2Radius
import Proof.LocalCalderon.CollarBG
import Proof.LocalCalderon.CutRegGeom
import Proof.LocalCalderon.CutRegRadius
import Proof.LocalCalderon.ENodeGlueDistance
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Tactic

public section
namespace LocalCalderon.Thm21.Geom.Trace
open Set Filter LocalCalderon.Thm21
open scoped Topology ContDiff

/-- The radial cutoff applied to the kernel before the product energy estimate. -/
@[expose] noncomputable def energyCutoff (t : ℝ) : ℝ := Real.smoothTransition (2 - t)

theorem energyCutoff_one {t : ℝ} (ht : t ≤ 1) : energyCutoff t = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith)

theorem energyCutoff_zero {t : ℝ} (ht : 2 ≤ t) : energyCutoff t = 0 :=
  Real.smoothTransition.zero_of_nonpos (by linarith)

theorem energyCutoff_range (t : ℝ) : energyCutoff t ∈ Icc (0 : ℝ) 1 :=
  ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩

theorem energyCutoff_contDiff : ContDiff ℝ ∞ energyCutoff :=
  Real.smoothTransition.contDiff.comp (contDiff_const.sub contDiff_id)

theorem energyCutoff_deriv_zero (j : ℕ) (hj : j ≠ 0) {t : ℝ}
    (ht : t ∉ Icc (1 : ℝ) 2) : iteratedFDeriv ℝ j energyCutoff t = 0 := by
  have h : t < 1 ∨ 2 < t := by
    by_contra! hh
    exact ht ⟨hh.1, hh.2⟩
  rcases h with h | h
  · have hf : energyCutoff =ᶠ[𝓝 t] (fun _ => (1 : ℝ)) := by
      filter_upwards [Iio_mem_nhds h] with u hu
      exact energyCutoff_one (le_of_lt hu)
    rw [(hf.iteratedFDeriv (𝕜 := ℝ) j).eq_of_nhds, iteratedFDeriv_const_of_ne hj]
    rfl
  · have hf : energyCutoff =ᶠ[𝓝 t] (fun _ => (0 : ℝ)) := by
      filter_upwards [Ioi_mem_nhds h] with u hu
      exact energyCutoff_zero (le_of_lt hu)
    rw [(hf.iteratedFDeriv (𝕜 := ℝ) j).eq_of_nhds, iteratedFDeriv_const_of_ne hj]
    rfl

theorem energyCutoff_jet_bounds (k : ℕ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ j ≤ k, ∀ t, ‖iteratedFDeriv ℝ j energyCutoff t‖ ≤ M := by
  have hjets (j : ℕ) : ∃ M : ℝ, 0 ≤ M ∧ ∀ t, ‖iteratedFDeriv ℝ j energyCutoff t‖ ≤ M := by
    by_cases hj : j = 0
    · exact ⟨1, zero_le_one, fun t => by
        rw [hj, norm_iteratedFDeriv_zero, Real.norm_of_nonneg (energyCutoff_range t).1]
        exact (energyCutoff_range t).2⟩
    · have hc := (energyCutoff_contDiff.continuous_iteratedFDeriv (by simp : (j : WithTop ℕ∞) ≤ ∞)).norm
      obtain ⟨M, hM⟩ := (isCompact_Icc (a := (1 : ℝ)) (b := 2)).bddAbove_image hc.continuousOn
      have hM' : ∀ t ∈ Icc (1 : ℝ) 2, ‖iteratedFDeriv ℝ j energyCutoff t‖ ≤ M :=
        fun t ht => hM ⟨t, ht, rfl⟩
      refine ⟨max 0 M, le_max_left _ _, fun t => ?_⟩
      by_cases ht : t ∈ Icc (1 : ℝ) 2
      · exact (hM' t ht).trans (le_max_right _ _)
      · rw [energyCutoff_deriv_zero j hj ht, norm_zero]
        exact le_max_left _ _
  choose M hM hMb using hjets
  refine ⟨∑ j ∈ Finset.range (k + 1), M j,
    Finset.sum_nonneg fun j _ => hM j, fun j hj t => (hMb j t).trans ?_⟩
  exact Finset.single_le_sum (fun i _ => hM i) (Finset.mem_range.mpr (by omega))

open MeasureTheory ENNReal

/-- The product-energy radial multiplier, before the independent center cutoff. -/
@[expose] noncomputable def energyRadialCutoff {n : ℕ} (C : Collar n) (m : ℕ) (s : ℝ)
    (p : P n) : ℝ := energyCutoff (C.d p.1 p.2 / C.z m s p.2)

/-- Local smoothness and derivative bounds for the actual multiplier. The
positive-order derivatives occur only on the closed transition band. -/
theorem energyRadialCutoff_jets {n : ℕ} (K : ℕ → ℝ) :
    ∃ m₀ : ℕ, ∃ A ≥ 0, ∀ m ≥ m₀, ∀ s ∈ Ioc (0 : ℝ) 1, ∀ (C : Collar n), C.Bounded K →
      ∀ p : P n, p.2 ∈ interior C.Y → p.1 ≠ p.2 →
        C.ed p.1 p.2 < ENNReal.ofReal (4 * C.z m s p.2) →
          ContDiffAt ℝ ∞ (energyRadialCutoff C m s) p ∧
          ∀ j ∈ Icc (1 : ℕ) 2,
            ‖iteratedFDeriv ℝ j (energyRadialCutoff C m s) p‖ ≤
                A * C.z m s p.2 ^ (-(j : ℤ)) ∧
            (C.d p.1 p.2 / C.z m s p.2 ∉ Icc (1 : ℝ) 2 →
               iteratedFDeriv ℝ j (energyRadialCutoff C m s) p = 0) := by
  obtain ⟨ρ, Cdist, hρ, hdist⟩ := CutReg.dist_regime (n := n) K
  obtain ⟨mr, hmr⟩ := radius_small (n := n) (ρ ^ 18) (by positivity)
  obtain ⟨M, -, hM⟩ := energyCutoff_jet_bounds 2
  obtain ⟨m₁, A₁, h₁⟩ := transition_cutoff_jets (n := n) K 1 energyCutoff_contDiff
    (fun j hj => hM j (hj.trans (by norm_num)))
  obtain ⟨m₂, A₂, h₂⟩ := transition_cutoff_jets (n := n) K 2 energyCutoff_contDiff hM
  let A := max 0 (max A₁ A₂)
  refine ⟨max mr (max m₁ m₂), A, le_max_left _ _,
    fun m hm s hs C hC p hy hne hhi => ?_⟩
  let z := C.z m s p.2
  have hr := BG.Collar_r_pos C hs.1 p.2 (m := m)
  have hz : 0 < z := Real.rpow_pos_of_pos hr _
  have hzρ : z ≤ ρ := by
    have h := Real.rpow_lt_rpow hr.le (hmr m ((le_max_left _ _).trans hm) s hs C p.2
      (interior_subset hy)) (by norm_num : 0 < (1 / 18 : ℝ))
    have he : (ρ ^ 18) ^ (1 / 18 : ℝ) = ρ := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hρ.le]
      norm_num
    rw [he] at h
    exact h.le
  have hNear : ‖p.1 - p.2‖ ≤ CutReg.EC n K * z := by
    by_contra! hh
    exact not_le_of_gt hhi (CutReg.ed_lower C hC hh)
  obtain ⟨hd, -, -⟩ := hdist C hC p.2 hy z hz hzρ p.1 hne hNear
  have hd' : ContDiffAt ℝ ∞ (fun q : P n => C.d q.1 q.2) p := by
    simpa only [Prod.mk.eta] using hd
  have hzs : ContDiffOn ℝ ∞ (C.z m s) C.Ωc := by
    unfold Collar.z
    exact (CutReg.r_contDiffOn C (m := m) hs.1).rpow contDiffOn_const
      (fun x _ => (BG.Collar_r_pos C (m := m) hs.1 x).ne')
  have hyc := CutReg.Y_sub_Ωc C (interior_subset hy)
  have hzp : ContDiffAt ℝ ∞ (fun q : P n => C.z m s q.2) p :=
    (hzs.contDiffAt (C.Ωc.isOpen.mem_nhds hyc)).comp p contDiffAt_snd
  let ratio := fun q : P n => C.d q.1 q.2 / C.z m s q.2
  have hra : ContDiffAt ℝ ∞ ratio p := hd'.div hzp hz.ne'
  refine ⟨energyCutoff_contDiff.contDiffAt.comp p hra, fun j hj => ?_⟩
  have hzero (h : ratio p ∉ Icc (1 : ℝ) 2) :
      iteratedFDeriv ℝ j (energyRadialCutoff C m s) p = 0 := by
    have hout : ratio p < 1 ∨ 2 < ratio p := by
      by_contra! hn
      exact h ⟨hn.1, hn.2⟩
    have hj0 : j ≠ 0 := Nat.ne_of_gt (zero_lt_one.trans_le hj.1)
    rcases hout with hout | hout
    · have he : energyRadialCutoff C m s =ᶠ[𝓝 p] fun _ => (1 : ℝ) := by
        filter_upwards [hra.continuousAt.preimage_mem_nhds (Iio_mem_nhds hout)] with q hq
        exact energyCutoff_one (le_of_lt hq)
      rw [(he.iteratedFDeriv (𝕜 := ℝ) j).eq_of_nhds, iteratedFDeriv_const_of_ne hj0]
      rfl
    · have he : energyRadialCutoff C m s =ᶠ[𝓝 p] fun _ => (0 : ℝ) := by
        filter_upwards [hra.continuousAt.preimage_mem_nhds (Ioi_mem_nhds hout)] with q hq
        exact energyCutoff_zero (le_of_lt hq)
      rw [(he.iteratedFDeriv (𝕜 := ℝ) j).eq_of_nhds, iteratedFDeriv_const_of_ne hj0]
      rfl
  refine ⟨?_, hzero⟩
  by_cases hband : ratio p ∈ Icc (1 : ℝ) 2
  · have hfin := (hhi.trans ENNReal.ofReal_lt_top).ne
    have hlo : ENNReal.ofReal (z / 2) ≤ C.ed p.1 p.2 := by
      apply (ENNReal.ofReal_le_iff_le_toReal hfin).2
      have h := (le_div_iff₀ hz).1 hband.1
      change z / 2 ≤ C.d p.1 p.2
      linarith
    have hup : C.ed p.1 p.2 ≤ ENNReal.ofReal (3 * z) := by
      apply (ENNReal.le_ofReal_iff_toReal_le hfin (by positivity)).2
      have h := (div_le_iff₀ hz).1 hband.2
      change C.d p.1 p.2 ≤ 3 * z
      linarith
    have hm' := (le_max_right mr (max m₁ m₂)).trans hm
    have hj' : j = 1 ∨ j = 2 := by have h := hj.1; have h' := hj.2; omega
    rcases hj' with rfl | rfl
    · exact (h₁ m ((le_max_left _ _).trans hm') s hs C hC p hy hlo hup).2.trans
        (mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (le_max_right _ _))
          (zpow_nonneg hz.le _))
    · exact (h₂ m ((le_max_right _ _).trans hm') s hs C hC p hy hlo hup).2.trans
        (mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (le_max_right _ _))
          (zpow_nonneg hz.le _))
  · rw [hzero hband, norm_zero]
    exact mul_nonneg (le_max_left _ _) (zpow_nonneg hz.le _)

end LocalCalderon.Thm21.Geom.Trace
#print axioms LocalCalderon.Thm21.Geom.Trace.energyCutoff_jet_bounds
#print axioms LocalCalderon.Thm21.Geom.Trace.energyRadialCutoff_jets
