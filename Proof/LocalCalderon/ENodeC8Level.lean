module

public import Proof.LocalCalderon.ENodeC8MTSwap
public import Proof.LocalCalderon.ENodeC8Src
import Proof.LocalCalderon.PropGerm
import Mathlib
import TauCeti.Analysis.Calculus.BumpFunction.FiniteDimension

@[expose] public section
noncomputable section
namespace LocalCalderon.Thm21.Geom.C8
open Set Filter Topology MeasureTheory TopologicalSpace
open scoped ContDiff
open LocalCalderon LocalCalderon.Thm21 MT Src
variable {n : ℕ}

theorem branch_smooth_germ (I : Interface n) {G : Matrix (Fin n) (Fin n) ℝ}
    (hG : G.PosDef) (c : ℝ) {p : P n} (hp : p.1 ≠ p.2)
    (s : P n → E n) (hs : ContDiff ℝ ∞ s) :
    ∃ f : P n → ℝ, ContDiff ℝ ∞ f ∧
      f =ᶠ[𝓝 p] (fun q => c * nrm G (q.1 - q.2) - I.ρ (s q)) := by
  let arg : P n → ℝ := fun q => qd G (fun i => (q.1 - q.2) i)
  have harg : ContDiff ℝ ∞ arg := contDiff_qd G
  have hpv : (fun i => (p.1 - p.2) i) ≠ 0 := by
    intro h
    apply hp
    apply sub_eq_zero.mp
    ext i
    exact congrFun h i
  have hpa : 0 < arg p := hG.dotProduct_mulVec_pos hpv
  let D := {q | 0 < arg q}
  have hD : IsOpen D := isOpen_lt continuous_const harg.continuous
  have hf : ContDiffOn ℝ ∞ (fun q => c * nrm G (q.1 - q.2) - I.ρ (s q)) D := by
    have hsq : ContDiffOn ℝ ∞ (fun q => Real.sqrt (arg q)) D :=
      harg.contDiffOn.sqrt fun q hq => ne_of_gt hq
    exact (contDiffOn_const.mul hsq).sub (I.smooth.comp hs).contDiffOn
  obtain ⟨f, hf', -, -, -, he⟩ :=
    hf.exists_contDiff_eventuallyEq_on_isCompact (isCompact_singleton (x := p)) hD
      (singleton_subset_iff.mpr hpa)
  exact ⟨f, hf', he p (mem_singleton p)⟩

/-- Widen agreement to a connected known side by unique continuation. -/
theorem srcProp_superset {L₁ L₂ : Op n} {U : Opens (E n)} {src : P n → ℂ}
    (h₁ : L₁.Admissible U) (h₂ : L₂.Admissible U) {p : P n} {S T : Set (P n)}
    (hS : IsOpen S) (hT : IsOpen T) (hST : S ⊆ T)
    (hbase : ∀ V ∈ 𝓝 p, ∃ N ∈ 𝓝 p, IsOpen N ∧ N ⊆ V ∧ N ⊆ UU U ∧
      IsConnected (N ∩ T) ∧ (N ∩ S).Nonempty)
    (hprop : SrcProp L₁ L₂ src p S) : SrcProp L₁ L₂ src p T := by
  intro N₀ hN₀
  obtain ⟨V, hV, hVN₀, hpropV⟩ := hprop N₀ hN₀
  obtain ⟨N, hN, hNo, hNV, hNU, hconn, hne⟩ :=
    hbase (interior V) (isOpen_interior.mem_nhds (mem_interior_iff_mem_nhds.mpr hV))
  refine ⟨N, hN, hNV.trans (interior_subset.trans hVN₀), fun F hF => ?_⟩
  obtain ⟨F', hF', hag⟩ := hpropV F (weakSrc_mono hF (inter_subset_inter_right _ hST))
  rw [hNo.interior_eq]
  refine ⟨F', weakSrc_mono hF' hNV, ?_⟩
  have hNN₀ : N ⊆ interior N₀ := hNV.trans (interior_mono hVN₀)
  exact weakSrc_unique h₁ h₂ (hNo.inter hT) hconn (inter_subset_left.trans hNU)
    (weakSrc_mono hF' (inter_subset_left.trans hNV))
    (weakSrc_mono hF (inter_subset_inter_left _ hNN₀))
    (hNo.inter hS) hne (inter_subset_inter_right _ hST)
    (ae_restrict_of_ae_restrict_of_subset (inter_subset_inter_left _ hNV) hag)


/-- At positive height, either lower endpoint supplies a strictly mixed-convex germ. -/
theorem positive_level_germ (I : Interface n)
    {g₁ g₂ : MetricField n} (hg₁ : SmoothElliptic I.U g₁)
    (hg₂ : SmoothElliptic I.U g₂) (heq : g₁ 0 = g₂ 0)
    {δ A : ℝ} (hδ : 0 < δ) (hδA : δ ≤ A) :
    ∃ r > 0, ∀ (c : ℝ) (p : P n), δ ≤ c → c ≤ A →
      ‖p.1‖ < r → ‖p.2‖ < r → p.1 ≠ p.2 →
      min (I.ρ p.1) (I.ρ p.2) = c * nrm (g₁ 0) (p.1 - p.2) →
      ∃ ρ : P n → ℝ, ContDiff ℝ ∞ ρ ∧ ρ p = 0 ∧ MixedTest g₁ g₂ ρ p ∧
        ∀ᶠ q in 𝓝 p, 0 < ρ q →
          min (I.ρ q.1) (I.ρ q.2) < c * nrm (g₁ 0) (q.1 - q.2) := by
  obtain ⟨rx, hrx, hx⟩ := mixedTest_level_x I hg₁ hg₂ heq hδ hδA
  obtain ⟨ry, hry, hy⟩ := mixedTest_level I hg₁ hg₂ heq hδ hδA
  refine ⟨min rx ry, lt_min hrx hry, ?_⟩
  intro c p hc hA hpx hpy hp hlevel
  have hG := hg₁.2 0 I.zero_mem
  rcases le_total (I.ρ p.1) (I.ρ p.2) with hlow | hlow
  · obtain ⟨ρ, hρ, he⟩ := branch_smooth_germ I hG c hp Prod.fst contDiff_fst
    refine ⟨ρ, hρ, ?_, hx c ρ p hc hA hρ (hpx.trans_le (min_le_left ..))
      (hpy.trans_le (min_le_left ..)) hp hlow he, ?_⟩
    · rw [he.self_of_nhds]
      rw [min_eq_left hlow] at hlevel
      exact sub_eq_zero.mpr hlevel.symm
    · filter_upwards [he] with q hq hpos
      exact (min_le_left ..).trans_lt (sub_pos.mp (hq ▸ hpos))
  · obtain ⟨ρ, hρ, he⟩ := branch_smooth_germ I hG c hp Prod.snd contDiff_snd
    refine ⟨ρ, hρ, ?_, hy c ρ p hc hA hρ (hpx.trans_le (min_le_right ..))
      (hpy.trans_le (min_le_right ..)) hp hlow he, ?_⟩
    · rw [he.self_of_nhds]
      rw [min_eq_right hlow] at hlevel
      exact sub_eq_zero.mpr hlevel.symm
    · filter_upwards [he] with q hq hpos
      exact (min_le_right ..).trans_lt (sub_pos.mp (hq ▸ hpos))

end LocalCalderon.Thm21.Geom.C8
