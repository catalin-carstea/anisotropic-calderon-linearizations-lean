module

public import Proof.LocalCalderon.ENodeE2CodexJoint
import Proof.LocalCalderon.ENodeE3Moments
import Mathlib

@[expose] public section
noncomputable section

namespace LocalCalderon.Thm21.E2Codex

open Set MeasureTheory Filter TopologicalSpace
open LocalCalderon.Thm21.E12 LocalCalderon.Thm21.Geom
open scoped ENNReal ContDiff Topology

variable {n : ℕ}

theorem defect_joint (hn : 2 ≤ n) (S : Setting n) {θ₀ : ℝ → ℝ} {m : ℕ} {s Cc : ℝ}
    {H R₁ R₂ : P n → ℂ} (hE : S.Errors θ₀ m s Cc H R₁ R₂)
    {Kbd : ℕ → ℝ} {Kc : ℝ} (hstd : S.Std Kbd Kc)
    (hK : L2LocOn S.C.innerTube (S.Kker θ₀ m s H))
    (hsmall : ∀ y ∈ S.C.Y, 3 * S.C.r m s y < S.C.R)
    (hcut : ContDiffOn ℝ ∞ (S.C.cut θ₀ m s) {p : P n | p.2 ∈ interior S.C.Y}) :
    WeakJoint S.L₁.appT S.L₂.app S.C.innerTube (e12Def S θ₀ m s H R₁) := by
  let F := e12Def S θ₀ m s H R₁
  have hFT : L2LocOn S.C.innerTube F := fun K hKT hKc =>
    (hK K hKT hKc).sub (rep_kernel_L2 hn S hE hsmall K hKT hKc)
  have hsub := e12_innerTube_ΩΩ S.C
  have hRep := rep_kernel_L2 hn S hE hsmall
  let gx := Cross.goodX_appT S.adm₁ S.C.Ω.isOpen
  let gy := Cross.goodY_app S.adm₂ S.C.Ω.isOpen
  have hyInt {Φ : P n → ℂ} (hΦ : TestOn S.C.innerTube Φ) :
      Integrable (fun p => F p * inY S.L₂.app Φ p) := by
    obtain ⟨hm, ⟨C, hC⟩, hz⟩ := gy Φ hΦ.1 hΦ.2.1
      (hΦ.2.2.trans (hsub.trans (Set.prod_mono (subset_univ _) le_rfl)))
    exact integrable_l2_mul hFT hΦ.2.1 hΦ.2.2 hm hC hz
  refine ⟨hFT, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · obtain ⟨hm, ⟨C, hC⟩, hz⟩ := gx Φ hΦ.1 hΦ.2.1
      (hΦ.2.2.trans (hsub.trans (Set.prod_mono le_rfl (subset_univ _))))
    have iK := integrable_l2_mul hK hΦ.2.1 hΦ.2.2 hm hC hz
    have iR := integrable_l2_mul hRep hΦ.2.1 hΦ.2.2 hm hC hz
    have hr := rep_equation_x hn S hE hsmall hΦ
    have hk := hE.2.2.2.2.2.2.1 Φ hΦ
    have he := integral_sub iK iR
    change (∫ p, (S.Kker θ₀ m s H p - repKernel S R₁ p) * inX S.L₁.appT Φ p) = 0
    simp only [sub_mul]
    exact he.trans (sub_eq_zero.mpr (hk.trans hr.symm))
  · refine GK.patch (fun f => ∫ p, F p * inY S.L₂.app f p) ?_ ?_ hΦ
    · intro ι t f hf
      have hf' : ∀ i ∈ t, TestOn ((S.C.Ω : Set (E n)) ×ˢ (S.C.Ω : Set (E n))) (f i) :=
        fun i hi => GK.testOn_mono hsub (hf i hi)
      simp only [GK.inY_finsum t hf', Finset.mul_sum]
      exact integral_finsetSum t (fun i hi => hyInt (hf i hi))
    · intro p hp
      obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp (e12_innerTube_open S.C) p hp
      let ρ := ε / 2
      have hρ : 0 < ρ := by dsimp [ρ]; positivity
      let A := Metric.ball p.1 ρ
      let B := Metric.ball p.2 ρ
      have hcb : Metric.closedBall p.1 ρ ×ˢ Metric.closedBall p.2 ρ ⊆ S.C.innerTube := by
        rw [_root_.closedBall_prod_same]
        exact (Metric.closedBall_subset_ball (by dsimp [ρ]; linarith)).trans hball
      have hAB : A ×ˢ B ⊆ S.C.innerTube :=
        (Set.prod_mono Metric.ball_subset_closedBall Metric.ball_subset_closedBall).trans hcb
      have hAΩ : A ⊆ S.C.Ω := fun a ha =>
        (hsub (hAB (show (a, p.2) ∈ A ×ˢ B from ⟨ha, Metric.mem_ball_self hρ⟩))).1
      have hBY : B ⊆ interior S.C.Y := fun b hb =>
        (hAB (show (p.1, b) ∈ A ×ˢ B from ⟨Metric.mem_ball_self hρ, hb⟩)).1
      have hBΩ : B ⊆ S.C.Ω := hBY.trans (interior_subset.trans S.C.Y_sub_Ω)
      have hFc : MemLp F 2 (volume.restrict (A ×ˢ B)) :=
        (hFT _ hcb ((isCompact_closedBall _ _).prod (isCompact_closedBall _ _))).mono_measure
          (Measure.restrict_mono
            (Set.prod_mono Metric.ball_subset_closedBall Metric.ball_subset_closedBall) le_rfl)
      have hAf : volume A ≠ ⊤ := Metric.isBounded_ball.measure_lt_top.ne
      have hBf : volume B ≠ ⊤ := Metric.isBounded_ball.measure_lt_top.ne
      let gA := Cross.goodOp_app S.adm₂ S.C.Ω.isOpen
      have hT : ∀ ψ φ, Cross.TestFn A ψ → Cross.TestFn B φ →
          ∫ p in A ×ˢ B, F p * (ψ p.1 * S.L₂.app φ p.2) = 0 := by
        intro ψ φ hψ hφ
        have hφΩ : Cross.TestFn (S.C.Ω : Set (E n)) φ := ⟨hφ.1, hφ.2.1, hφ.2.2.trans hBΩ⟩
        rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun q hq => by
          by_cases hx : q.1 ∈ A
          · have hzero : S.L₂.app φ q.2 = 0 :=
              gA.zero φ hφΩ q.2 (fun ht => hq ⟨hx, hφ.2.2 ht⟩)
            simp [hzero]
          · have hzero : ψ q.1 = 0 := image_eq_zero_of_notMem_tsupport (fun ht => hx (hψ.2.2 ht))
            simp [hzero])]
        obtain ⟨Mb, hb⟩ := gA.bdd φ hφΩ
        obtain ⟨Mψ, hψb⟩ := hψ.1.continuous.bounded_above_of_compact_support hψ.2.1
        have hiK := integrable_l2_tensor hK hAB hψ.2.1 hφ.2.1 hψ.2.2 hφ.2.2
          hψ.1.continuous.aestronglyMeasurable (gA.meas φ hφΩ) (ae_of_all _ hψb) hb
          (fun _ hx => image_eq_zero_of_notMem_tsupport hx) (gA.zero φ hφΩ)
        have hiR := integrable_l2_tensor hRep hAB hψ.2.1 hφ.2.1 hψ.2.2 hφ.2.2
          hψ.1.continuous.aestronglyMeasurable (gA.meas φ hφΩ) (ae_of_all _ hψb) hb
          (fun _ hx => image_eq_zero_of_notMem_tsupport hx) (gA.zero φ hφΩ)
        have he := rep_equation_y_rectangle hn S hE hstd hK hsmall hcut hAB hAΩ hBY hψ hφ
        have hi := integral_sub hiK hiR
        change (∫ q, (S.Kker θ₀ m s H q - repKernel S R₁ q) * (ψ q.1 * S.L₂.app φ q.2)) = 0
        simp only [sub_mul]
        exact hi.trans (sub_eq_zero.mpr he.symm)
      have hfibre := Cross.ae_fibre_y (GK.goodOp_mono gA hBΩ)
        Metric.isOpen_ball hAf hBf hFc hT
      refine ⟨ρ, hρ, hAB, fun f hf => ?_⟩
      rw [Cross.integral_inY_eq gy (Set.prod_mono (subset_univ A) hBΩ) hf]
      exact Cross.prod_of_fibre_y (GK.goodY_mono gy hBΩ) hAf hBf hFc hfibre hf

/-- E2, the commutation and Green representation on the inner tube. -/
theorem lemma_inner : InnerStmt n := by
  intro hn K Kc θ₀ hθ
  obtain ⟨m₀, hm₀⟩ := e3_threshold hn K hθ
  refine ⟨m₀, fun m hm s hs S hstd _ _ N H Cc R₁ R₂ hext hE => ?_⟩
  obtain ⟨hcut, hsmall⟩ := hm₀ m hm s hs S.C hstd.bounded
  have hk := e12_Kker_L2 S hθ hs.1 hcut hext
  obtain ⟨c2, c1, c0, hB⟩ := hstd.bform
  refine ⟨fun ψ φ hψ hψc hψΩ hφ hφc hφY => ?_, ?_⟩
  · exact commutation_all hn S hE hk hsmall hcut hB ⟨hψ, hψc, hψΩ⟩ ⟨hφ, hφc, hφY⟩
  · exact e12_inner_rep_of_joint hn S hstd hext hE (defect_joint hn S hE hstd hk hsmall hcut)

#print axioms lemma_inner

end LocalCalderon.Thm21.E2Codex
