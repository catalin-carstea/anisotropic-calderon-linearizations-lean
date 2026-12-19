module

public import Proof.LocalCalderon.CollarD5SweepOrder
public import Proof.LocalCalderon.ENodeC8KnownSide
import Proof.LocalCalderon.CollarD1Tools
import Proof.LocalCalderon.PropGerm
import Mathlib

/-! Smooth distance germs and local continuation for the moving front. -/

@[expose] public section
noncomputable section
namespace LocalCalderon.Thm21.Geom
open Set Filter TopologicalSpace LocalCalderon.Thm21 D4X D4Local C8 C8.Src
open scoped ContDiff Topology
variable {n : ℕ}

/-- The distance phase has a globally smooth representative of its local germ. -/
theorem ell_smooth_germ (K : ℕ → ℝ) :
    ∃ m₀ : ℕ, ∀ m ≥ m₀, ∀ s ∈ Ioc (0 : ℝ) 1, ∀ C : Collar n, C.Bounded K →
      ∀ p ∈ C.Near m s, ∃ f : P n → ℝ, ContDiff ℝ ∞ f ∧ f =ᶠ[𝓝 p] C.ell m s := by
  obtain ⟨Λ, B, ρ, Cj, mp, hΛ, _, _, hpack⟩ := near_pack (n := n) K
  obtain ⟨a, ha, J, hbg⟩ := BG.bg n Λ B hΛ
  have hL : 0 < Real.sqrt (Lg n K) := by
    apply Real.sqrt_pos.mpr
    linarith [one_le_Lg' (n := n) K]
  obtain ⟨ms, hS⟩ := near_scaled_small (n := n) K (a / Real.sqrt (Lg n K)) (by positivity)
  refine ⟨mp + ms, fun m hm s hs C hC p hp => ?_⟩
  obtain ⟨_, G, _, _, _, _, Hgerm⟩ := hpack m (by omega) s hs C hC p hp
  let b := bS K C m s p.2
  let k := kS K C m s p.2
  let z : P n → P n := fun q => (aff p.2 b q.1, aff p.2 b q.2)
  let V : Set (P n) := (Metric.ball 0 a ×ˢ Metric.ball 0 a) ∩ offDiag
  have hV : IsOpen V := (Metric.isOpen_ball.prod Metric.isOpen_ball).inter isClosed_diagonal.isOpen_compl
  have hξ : ‖aff p.2 b p.1‖ < a := by
    have H := hS m (by omega) s hs C hC p hp
    rw [lt_div_iff₀ hL] at H
    rw [aff, norm_smul, Real.norm_of_nonneg G.b_pos.le]
    change (Real.sqrt (Lg n K) * C.β m s p.2) * ‖p.1 - p.2‖ < a
    calc
      _ = C.β m s p.2 * ‖p.1 - p.2‖ * Real.sqrt (Lg n K) := by ring
      _ < _ := H
  have hzp : z p ∈ V := by
    refine ⟨⟨(by rw [_root_.Metric.mem_ball, dist_zero_right]; exact hξ), by simpa [z, aff_self] using ha⟩, ?_⟩
    change aff p.2 b p.1 ≠ aff p.2 b p.2
    rw [aff_self, aff]
    exact smul_ne_zero G.b_pos.ne' (sub_ne_zero.mpr hp.2.1)
  have hdB : ContDiffOn ℝ ∞ (dB k) V := by
    intro q hq
    exact (hbg k G.smooth G.symm G.ell G.jets q hq.1.1 hq.1.2 hq.2).1.contDiffWithinAt
  obtain ⟨F, hF, he⟩ := Construct.exists_contDiff_eventuallyEq hV hdB hzp
  have hz : ContDiff ℝ ∞ z := by
    dsimp [z, aff]
    fun_prop
  let a₁ := (C.r m s p.2 * b)⁻¹
  refine ⟨fun q => a₁ * F (z q), contDiff_const.mul (hF.comp hz), ?_⟩
  have hg := hz.continuous.continuousAt.eventually he
  filter_upwards [hg, Hgerm] with q hq heq
  change F (z q) = dB k (z q) at hq
  rw [hq]
  exact heq.symm

/-- The mixed Hessian test depends only on the germ of the defining function. -/
theorem mixedTest_of_eventuallyEq {g₁ g₂ : MetricField n} {f ρ : P n → ℝ} {p : P n}
    (he : f =ᶠ[𝓝 p] ρ) (hρ : MixedTest g₁ g₂ ρ p) : MixedTest g₁ g₂ f p := by
  have h1 := he.fderiv (𝕜 := ℝ)
  have h2 (v : P n) :
      fderiv ℝ (fun q => fderiv ℝ f q v) p = fderiv ℝ (fun q => fderiv ℝ ρ q v) p := by
    have hev : (fun q => fderiv ℝ f q v) =ᶠ[𝓝 p] (fun q => fderiv ℝ ρ q v) :=
      h1.mono fun _ h => congrArg (fun L : P n →L[ℝ] ℝ => L v) h
    exact hev.fderiv_eq
  simpa only [MixedTest, h1.eq_of_nhds, h2] using hρ

/-- Apply the mixed Carleman germ theorem along the distance sphere, including the
local particular solution for the source in the second equation. -/
theorem front_srcProp (K : ℕ → ℝ) (C₀ : ℝ) :
    ∃ m₀ : ℕ, ∀ m ≥ m₀, ∀ s ∈ Ioc (0 : ℝ) 1, ∀ S : Setting n, S.C.Bounded K →
      S.C.MetricBound C₀ m s → ∀ p ∈ S.C.Near m s, S.C.ell m s p = 1 / 2 →
        SrcProp S.L₁ S.L₂ S.src p {q | 1 / 2 < S.C.ell m s q} := by
  obtain ⟨ms, hS⟩ := ell_smooth_germ (n := n) K
  obtain ⟨mt, hT⟩ := level_mixed_test (n := n) K C₀
  obtain ⟨mn, hN⟩ := exists_minimizing_adm_near (n := n) K
  refine ⟨ms + mt + mn, fun m hm s hs S hC hM p hp hL => ?_⟩
  obtain ⟨f, hf, he⟩ := hS m (by omega) s hs S.C hC p hp
  let ρ := fun q => f q - 1 / 2
  have hρ : ContDiff ℝ ∞ ρ := hf.sub contDiff_const
  have hρ0 : ρ p = 0 := by simp [ρ, he.eq_of_nhds, hL]
  have he' : ρ =ᶠ[𝓝 p] (fun q => S.C.ell m s q - 1 / 2) :=
    he.mono fun q hq => by simp [ρ, hq]
  have ht := mixedTest_of_eventuallyEq he' (hT m (by omega) s hs S.C hC hM p hp hL)
  obtain ⟨c, ha, _, _, _, _⟩ := hN m (by omega) s hs S.C hC p hp
  have hxΩ : p.1 ∈ S.C.Ω := S.C.Ωc_sub (ha.2.2.1 ▸ ha.2.2.2 1 ⟨zero_le_one, le_rfl⟩)
  have hyΩ : p.2 ∈ S.C.Ω := S.C.Ωc_sub (ha.2.1 ▸ ha.2.2.2 0 ⟨le_rfl, zero_le_one⟩)
  have hpU : p ∈ UU S.C.Ω := ⟨⟨hxΩ, hyΩ⟩, hp.2.1⟩
  have hJ : JointProp S.L₁ S.L₂ p {q | 0 < ρ q} :=
    prop_germ S.adm₁ S.adm₂ (S.C.gm 0) (S.C.gm 1)
      ⟨S.C.gm_smooth 0, S.C.gm_posDef 0⟩ ⟨S.C.gm_smooth 1, S.C.gm_posDef 1⟩
      (S.κ 0) (S.κ 1) S.pr₁ S.pr₂ ρ hρ p hpU.1 hρ0 ht
  apply srcProp_eventuallyEq (S := {q | 0 < ρ q})
  · filter_upwards [he'] with q hq
    rw [hq, sub_pos]
  · exact srcProp_of_jointProp S.adm₁ S.adm₂ S.src_l2 S.src_joint hpU hJ

end LocalCalderon.Thm21.Geom
