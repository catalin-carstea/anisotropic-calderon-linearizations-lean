module
public import Proof.LocalCalderon.ENodeE5R1Int
public import Proof.LocalCalderon.ENodeE5Coef
import Proof.LocalCalderon.ENodeE3MassB
import Proof.LocalCalderon.ENodeGlue
import Proof.LocalCalderon.ENodeGlueMetric
import Mathlib

@[expose] public section
noncomputable section
namespace LocalCalderon.Thm21.Geom.E5
open LocalCalderon.Thm21 LocalCalderon.Thm21.Geom Set Filter MeasureTheory Metric
open scoped ContDiff Topology ENNReal
variable {n : ℕ}

theorem r1_fubini (S : Setting n) (θ₀ : ℝ → ℝ) (m : ℕ) (s Cc : ℝ)
    (H R₁ R₂ : P n → ℂ) (h : S.Errors θ₀ m s Cc H R₁ R₂)
    (hsmall : ∀ y ∈ S.C.Y, 3 * S.C.r m s y < S.C.R)
    {D : Set (E n)} (hD : IsCompact D) (hDY : D ⊆ interior S.C.Y)
    {g : E n → ℂ} (hgm : AEStronglyMeasurable g volume) {Bg : ℝ}
    (hg : ∀ᵐ x ∂volume, ‖g x‖ ≤ Bg) (hg0 : ∀ x ∉ D, g x = 0)
    {v : E n → ℂ} (hv : ContinuousOn v S.C.Ω) :
    Integrable (fun y => mom1 R₁ v y * g y) ∧
    (∫ p, R₁ p * (v p.1 * g p.2)) = ∫ y, mom1 R₁ v y * g y := by
  obtain ⟨Kc, hKc, hKcΩc, hnear⟩ := S.C.near_collar
  have hKcΩ : Kc ⊆ S.C.Ω := hKcΩc.trans S.C.Ωc_sub
  let Z := e3Z S.C m s Kc D
  have hZc : IsCompact Z := e3_Z_compact S.C m s hKc hKcΩ hD (hDY.trans interior_subset)
  have hZT : Z ⊆ S.C.innerTube := e3_Z_tube S.C m s hDY hsmall
  have hint : Integrable (fun p : P n => R₁ p * (v p.1 * g p.2)) :=
    e3_integrable_prod (D := Kc) hD (W := Z) inter_subset_left (h.2.2.1 Z hZT hZc)
      hgm hg (fun p hR hgp => by
        obtain ⟨hy, -, -, hd⟩ := h.1 p hR
        have hlt := e3_lt_two_R S.C m s hsmall (interior_subset hy) hd
        rw [S.C.enode_ed_symm] at hlt
        exact ⟨⟨(hnear p.2 (interior_subset hy) p.1 hlt).1,
          not_not.mp (mt (hg0 p.2) hgp)⟩, hd⟩)
      (e3_memLp_contOn hv hKc hKcΩ)
  have hslice (y : E n) : (∫ x, R₁ (x,y) * (v x * g y)) = mom1 R₁ v y * g y := by
    simp only [mom1, ← integral_mul_const]
    congr 1
    funext x
    ring
  exact ⟨hint.integral_prod_right.congr (ae_of_all _ hslice),
    (integral_prod_symm _ hint).trans (integral_congr_ae (ae_of_all _ hslice))⟩

theorem r1_identity (S : Setting n) (θ₀ : ℝ → ℝ) (m : ℕ) (s Cc : ℝ)
    (H R₁ R₂ : P n → ℂ) (h : S.Errors θ₀ m s Cc H R₁ R₂)
    (hsmall : ∀ y ∈ S.C.Y, 3 * S.C.r m s y < S.C.R)
    {D : Set (E n)} (hD : IsCompact D) (hDY : D ⊆ interior S.C.Y)
    {g : E n → ℂ} (hgm : AEStronglyMeasurable g volume) {Bg : ℝ}
    (hg : ∀ᵐ x ∂volume, ‖g x‖ ≤ Bg) (hg0 : ∀ x ∉ D, g x = 0)
    {l : ℕ} (hl : l ≤ 1) {q : ℕ} {Cf : ℝ} {Vf : Fin q → E n → ℂ} (hV : S.C.JetFamily l Cf Vf)
    (Sop : (E n → ℂ) → E n → ℂ) (hSop : LocOp l Sop)
    (hmom : ∀ k, (fun y => mom1 R₁ (Vf k) y + Sop (Vf k) y)
      =ᵐ[volume.restrict (interior S.C.Y)] 0)
    {φ : E n → ℂ} (hφ : ContDiff ℝ ∞ φ) :
    Integrable (fun y => Sop φ y * g y) ∧
    (∫ y, (mom1 R₁ φ y + Sop φ y) * g y) =
      (∫ p, R₁ p * (φ p.1 * g p.2)) + ∫ y, Sop φ y * g y := by
  have hφ1 : ContDiff ℝ 1 φ := hφ.of_le (by simp)
  obtain ⟨c, hcm, hcv⟩ := jet_coef S.C hV hφ1
  have hDΩ : D ⊆ S.C.Ω := fun y hy => S.C.Y_sub_Ω (interior_subset (hDY hy))
  have hcb (k : Fin q) : ∃ Bc, 0 ≤ Bc ∧ ∀ y ∈ D, ‖c y k‖ ≤ Bc := by
    let f := fun y => Real.sqrt q * Cf * ((n + 1) * (‖φ y‖ + ‖fderiv ℝ φ y‖))
    have hf : Continuous f := by
      exact continuous_const.mul (continuous_const.mul
        (hφ.continuous.norm.add (hφ1.continuous_fderiv (by simp)).norm))
    obtain ⟨B, hB⟩ := hD.bddAbove_image hf.continuousOn
    refine ⟨max 0 B, le_max_left _ _, fun y hy => ?_⟩
    refine (Finset.single_le_sum (f := fun k => ‖c y k‖) (fun _ _ => norm_nonneg _) (Finset.mem_univ k)).trans ?_
    exact ((hcv y (hDΩ hy)).2.2.trans (hB ⟨y, hy, rfl⟩)).trans (le_max_right _ _)
  have hi (k : Fin q) : Integrable (fun y => mom1 R₁ (Vf k) y * (c y k * g y)) := by
    obtain ⟨Bc, hBc, hbc⟩ := hcb k
    refine (r1_fubini S θ₀ m s Cc H R₁ R₂ h hsmall hD hDY
      ((hcm k).aestronglyMeasurable.mul hgm) (Bg := Bc * max 0 Bg) ?_
      (fun x hx => by simp [hg0 x hx]) (hV.1 k).1.continuousOn).1
    filter_upwards [hg] with x hx
    change ‖c x k * g x‖ ≤ Bc * max 0 Bg
    by_cases hxd : x ∈ D
    · rw [norm_mul]
      exact mul_le_mul (hbc x hxd) (hx.trans (le_max_right _ _)) (norm_nonneg _) hBc
    · simp only [hg0 x hxd, mul_zero, norm_zero]
      positivity
  have hme : ∀ᵐ y ∂volume, y ∈ D → ∀ k, mom1 R₁ (Vf k) y + Sop (Vf k) y = 0 :=
    (ae_restrict_iff' hD.measurableSet).1 (ae_all_iff.2 fun k =>
      ae_restrict_of_ae_restrict_of_subset hDY (hmom k))
  have hse : (fun y => Sop φ y * g y) =ᵐ[volume]
      fun y => -(∑ k, mom1 R₁ (Vf k) y * (c y k * g y)) := by
    filter_upwards [hme] with y hy
    by_cases hyD : y ∈ D
    · have hyΩ := hDΩ hyD
      have hd (k) : DifferentiableAt ℝ (Vf k) y :=
        ((hV.1 k).1.contDiffAt (S.C.Ω.isOpen.mem_nhds hyΩ)).differentiableAt (by norm_cast)
      rw [← locop_jet hl hSop hd (hcv y hyΩ).1 (hcv y hyΩ).2.1,
        Finset.sum_mul, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [eq_neg_of_add_eq_zero_right (hy hyD k)]
      ring
    · simp [hg0 y hyD]
  have hIS : Integrable (fun y => Sop φ y * g y) :=
    (integrable_finsetSum _ (fun k _ => hi k)).neg.congr hse.symm
  have hIf := r1_fubini S θ₀ m s Cc H R₁ R₂ h hsmall hD hDY hgm hg hg0 hφ.continuous.continuousOn
  refine ⟨hIS, ?_⟩
  simpa only [add_mul, ← hIf.2] using integral_add hIf.1 hIS

end LocalCalderon.Thm21.Geom.E5
