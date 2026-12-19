module

public import Proof.LocalCalderon.Thm21Defs
public import Proof.LocalCalderon.PropGermCyl
public import Proof.LocalCalderon.PropGermJoint
public import Proof.LocalCalderon.ProductUCP
import Mathlib

/-! Uniqueness of the extension in Proposition 2.2 (TeX 2610–2626): every point of the
positive side is joined, by a segment along a fixed transversal direction, to the arm on which
the extension agrees with the given solution; the product unique continuation theorem then
propagates the agreement. Also the elementary inequalities used for the choice of the
parameters. -/

@[expose] public section
noncomputable section
namespace LocalCalderon.Thm21.PG
open Set Metric Filter Topology MeasureTheory TopologicalSpace
open scoped ContDiff

variable {n : ℕ}

/-- Monotonicity with a rate along a line. -/
theorem seg_mono {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {f : X → ℝ}
    (hf : Differentiable ℝ f) (hfc : Continuous f) {z w : X} {m T : ℝ}
    (h : ∀ t ∈ Icc (0 : ℝ) T, m ≤ fderiv ℝ f (z + t • w) w) :
    ∀ s ∈ Icc (0 : ℝ) T, ∀ t ∈ Icc (0 : ℝ) T, s ≤ t → f (z + s • w) + m * (t - s) ≤ f (z + t • w) := by
  set g : ℝ → ℝ := fun t => f (z + t • w) - m * t with hg
  have hd : ∀ t, HasDerivAt g (fderiv ℝ f (z + t • w) w - m) t := by
    intro t
    have h1 : HasDerivAt (fun t : ℝ => z + t • w) w t := by
      simpa using ((hasDerivAt_id t).smul_const w).const_add z
    have h2 := (hf (z + t • w)).hasFDerivAt.comp_hasDerivAt t h1
    exact (h2.sub ((hasDerivAt_id t).const_mul m)).congr_deriv (by simp)
  have hmono : MonotoneOn g (Icc 0 T) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 T) ?_ ?_ ?_
    · exact (Continuous.continuousOn (by
        exact (hfc.comp (continuous_const.add (continuous_id.smul continuous_const))).sub
          (continuous_const.mul continuous_id)))
    · exact fun t _ => (hd t).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [interior_Icc] at ht
      rw [(hd t).deriv]
      linarith [h t (Ioo_subset_Icc_self ht)]
  intro s hs t ht hst
  have := hmono hs ht hst
  simp only [hg] at this
  linarith

/-- Agreement on an open set propagates along segments (TeX 2610–2626). -/
theorem uniq_of_segments {L₁ L₂ : Op n} {U₁ U₂ : Opens (E n)} (h₁ : L₁.Admissible U₁)
    (h₂ : L₂.Admissible U₂) {W G : Set (P n)} (hW : IsOpen W)
    (hWU : W ⊆ (U₁ : Set (E n)) ×ˢ (U₂ : Set (E n))) (hG : IsOpen G) {H : P n → ℂ}
    (hH : WeakJoint L₁.appT L₂.app W H) (hH0 : H =ᵐ[volume.restrict (W ∩ G)] 0)
    (hseg : ∀ q ∈ W, ∃ w : P n, segment ℝ q (q + w) ⊆ W ∧ q + w ∈ G) :
    H =ᵐ[volume.restrict W] 0 := by
  refine ae_zero_of_local fun q hq => ?_
  obtain ⟨w, hsW, hwG⟩ := hseg q hq
  have hsc : IsCompact (segment ℝ q (q + w)) := by
    rw [segment_eq_image']
    exact isCompact_Icc.image (by fun_prop)
  obtain ⟨δ, hδ, hδW⟩ := hsc.exists_thickening_subset_open hW hsW
  set V := Metric.thickening δ (segment ℝ q (q + w)) with hV
  have hVo : IsOpen V := Metric.isOpen_thickening
  have hVc : Convex ℝ V := (convex_segment q (q + w)).thickening δ
  have hqV : q ∈ V := Metric.self_subset_thickening hδ _ (left_mem_segment ℝ q (q + w))
  have hwV : q + w ∈ V := Metric.self_subset_thickening hδ _ (right_mem_segment ℝ q (q + w))
  refine ⟨V, hVo, hqV, hδW, ?_⟩
  refine productUCP h₁ h₂ hVo ⟨⟨q, hqV⟩, hVc.isPreconnected⟩ (hδW.trans hWU)
    (weakJoint_mono hH hδW) (V := V ∩ (W ∩ G)) (hVo.inter (hW.inter hG))
    ⟨q + w, hwV, hδW hwV, hwG⟩ inter_subset_left ?_
  exact ae_restrict_of_ae_restrict_of_subset inter_subset_right hH0

/-- The segment along the transversal direction from a point of the inner cylinder to the
annulus (TeX 2612–2618). -/
theorem seg_exists {ψ : E n → ℝ} (hψ : ContDiff ℝ ∞ ψ) {lam : E n →L[ℝ] ℝ} {ν y₀ : E n}
    (hν : lam ν = 1) {rs ℓ b R δ tS tO T : ℝ} (hT : 0 ≤ T)
    (hder : ∀ y ∈ ball y₀ rs, 1 / 2 ≤ fderiv ℝ ψ y ν)
    (hball : ∀ y ∈ box ψ lam ν y₀ rs (-ℓ) b R ∩
        {y | -δ < ψ y ∧ ψ y < tO ∧ ‖zt lam ν y₀ y‖ < R / 8},
      ∀ t ∈ Icc (0 : ℝ) T, y + t • ν ∈ ball y₀ rs)
    (h2 : tO ≤ b) (h3 : tS < tO) (h4 : (tS + tO) / 2 ≤ -δ + T / 2) {y : E n}
    (hy : y ∈ box ψ lam ν y₀ rs (-ℓ) b R ∩
        {y | -δ < ψ y ∧ ψ y < tO ∧ ‖zt lam ν y₀ y‖ < R / 8}) :
    ∃ t ∈ Icc (0 : ℝ) T, (∀ s ∈ Icc (0 : ℝ) t, y + s • ν ∈ box ψ lam ν y₀ rs (-ℓ) b R ∩
        {y | -δ < ψ y ∧ ψ y < tO ∧ ‖zt lam ν y₀ y‖ < R / 8}) ∧
      y + t • ν ∈ box ψ lam ν y₀ rs (-ℓ) b R ∩ {y | tS < ψ y ∨ R / 4 < ‖zt lam ν y₀ y‖} := by
  have hmono := seg_mono (hψ.differentiable (by simp)) hψ.continuous (z := y) (w := ν)
    (m := 1 / 2) (T := T) fun t ht => hder _ (hball y hy t ht)
  have hzt : ∀ s : ℝ, zt lam ν y₀ (y + s • ν) = zt lam ν y₀ y := fun s => zt_add_smul lam hν y₀ y s
  obtain ⟨⟨hyb, hya, hyb', hyR⟩, hy1, hy2, hy3⟩ := hy
  set s₀ := (tS + tO) / 2 with hs₀
  by_cases hc : s₀ ≤ ψ y
  · refine ⟨0, ⟨le_rfl, hT⟩, fun s hs => ?_, ?_⟩
    · have : s = 0 := le_antisymm hs.2 hs.1
      subst this
      rw [zero_smul, add_zero]
      exact ⟨⟨hyb, hya, hyb', hyR⟩, hy1, hy2, hy3⟩
    · simp only [zero_smul, add_zero]
      exact ⟨⟨hyb, hya, hyb', hyR⟩, Or.inl (by linarith)⟩
  · push Not at hc
    have hcont : ContinuousOn (fun t : ℝ => ψ (y + t • ν)) (Icc 0 T) :=
      (hψ.continuous.comp (continuous_const.add (continuous_id.smul continuous_const))).continuousOn
    have hTv : s₀ ≤ ψ (y + T • ν) := by
      have := hmono 0 ⟨le_rfl, hT⟩ T ⟨hT, le_rfl⟩ hT
      simp only [zero_smul, add_zero] at this
      linarith
    obtain ⟨t, ht, hft⟩ := intermediate_value_Icc hT hcont
      ⟨by simp only [zero_smul, add_zero]; exact hc.le, hTv⟩
    have hseg : ∀ s ∈ Icc (0 : ℝ) t, ψ y ≤ ψ (y + s • ν) ∧ ψ (y + s • ν) ≤ s₀ := by
      intro s hs
      have hsT : s ∈ Icc (0 : ℝ) T := ⟨hs.1, hs.2.trans ht.2⟩
      have a1 := hmono 0 ⟨le_rfl, hT⟩ s hsT hs.1
      have a2 := hmono s hsT t ht hs.2
      simp only [zero_smul, add_zero] at a1
      simp only at hft
      have := hs.1
      have := hs.2
      constructor <;> linarith
    refine ⟨t, ht, fun s hs => ?_, ?_⟩
    · obtain ⟨a1, a2⟩ := hseg s hs
      refine ⟨⟨hball _ ⟨⟨hyb, hya, hyb', hyR⟩, hy1, hy2, hy3⟩ s ⟨hs.1, hs.2.trans ht.2⟩,
        by linarith, by linarith, by rw [hzt]; exact hyR⟩, by linarith, by linarith,
        by rw [hzt]; exact hy3⟩
    · obtain ⟨a1, a2⟩ := hseg t ⟨ht.1, le_rfl⟩
      simp only at hft
      refine ⟨⟨hball _ ⟨⟨hyb, hya, hyb', hyR⟩, hy1, hy2, hy3⟩ t ht, by linarith, by linarith,
        by rw [hzt]; exact hyR⟩, Or.inl (by linarith)⟩

/-- Points of the cylinder lie close to the centre. -/
theorem box_close {ψ : E n → ℝ} {lam : E n →L[ℝ] ℝ} {ν x₀ : E n} {rs ℓ b R : ℝ}
    (hlow : ∀ x ∈ ball x₀ rs, ‖x - x₀‖ ≤ 2 * (‖zt lam ν x₀ x‖ + |ψ x| * ‖ν‖)) (hbℓ : b ≤ ℓ) :
    ∀ x ∈ box ψ lam ν x₀ rs (-ℓ) b R, ‖x - x₀‖ ≤ 2 * (R + ℓ * ‖ν‖) := by
  intro x ⟨hxb, h1, h2, h3⟩
  refine (hlow x hxb).trans ?_
  have : |ψ x| ≤ ℓ := abs_le.2 ⟨by linarith, by linarith⟩
  have := mul_le_mul_of_nonneg_right this (norm_nonneg ν)
  linarith

/-- The weight inequality in the first variable (TeX 2600–2606). -/
theorem gap_x {s d L c a ℓ δ : ℝ} (ha0 : 0 < a) (ha : a * L ^ 2 = c) (hs : |s| ≤ L * d)
    (hsl : -ℓ ≤ s) (hδ : 400 * δ = a * ℓ ^ 2) (haℓ : a * ℓ ≤ 1 / 2) :
    -ℓ + 400 * δ ≤ s + c * d ^ 2 := by
  obtain ⟨h1, h2⟩ := abs_le.1 hs
  have hsq : s ^ 2 ≤ (L * d) ^ 2 := by nlinarith
  have hcd : a * s ^ 2 ≤ c * d ^ 2 := by
    rw [← ha]; nlinarith
  have hf : 0 ≤ (s + ℓ) * (1 + a * (s - ℓ)) := by
    apply mul_nonneg (by linarith)
    nlinarith
  nlinarith

/-- The weight inequality off the axis (TeX 2600–2606). -/
theorem gap_z {d Lz c R ℓ : ℝ} (hLz : 0 < Lz) (hc : 0 < c) (hz : R / 4 ≤ Lz * d) (hR : 0 < R)
    (hℓ : 32 * ℓ * Lz ^ 2 < c * R ^ 2) : 2 * ℓ < c * d ^ 2 := by
  have h1 : R ^ 2 ≤ 16 * (Lz * d) ^ 2 := by nlinarith
  have h2 : 32 * ℓ * Lz ^ 2 < 16 * Lz ^ 2 * (c * d ^ 2) := by nlinarith
  have h3 : 0 < 16 * Lz ^ 2 := by positivity
  nlinarith

/-- Positivity of the defining function from the weight inequality. -/
theorem rho_pos {v K S : ℝ} (hK : 0 < K) (hS : 0 < S) (h : S ≤ v + K / 2 * (v * v))
    (hs : |v| < 1 / K) : 0 < v := by
  by_contra hv
  push Not at hv
  have h1 : -(1 / K) < v := (abs_lt.1 hs).1
  have h2 : K * v > -1 := by
    have := mul_lt_mul_of_pos_left h1 hK
    rw [mul_neg, mul_one_div_cancel hK.ne'] at this
    linarith
  nlinarith

/-- The choice of the parameters (TeX 2594–2600). -/
theorem params {m Nν a c Lz : ℝ} (hm : 0 < m) (hN : 0 < Nν) (ha : 0 < a) (hc : 0 < c)
    (hLz : 0 < Lz) :
    ∃ R ℓ δ : ℝ, 0 < R ∧ R ≤ m / 16 ∧ 0 < ℓ ∧ ℓ * Nν ≤ m / 16 ∧ a * ℓ ≤ 1 / 2 ∧
      32 * ℓ * Lz ^ 2 < c * R ^ 2 ∧ 0 < δ ∧ 400 * δ = a * ℓ ^ 2 ∧ 800 * δ ≤ ℓ := by
  set R := m / 16
  have hR : 0 < R := by positivity
  set ℓ := min (m / (16 * Nν)) (min (1 / (2 * a)) (c * R ^ 2 / (64 * Lz ^ 2)))
  have hℓ : 0 < ℓ := lt_min (by positivity) (lt_min (by positivity) (by positivity))
  have e1 : ℓ * Nν ≤ m / 16 := by
    have := min_le_left (m / (16 * Nν)) (min (1 / (2 * a)) (c * R ^ 2 / (64 * Lz ^ 2)))
    rw [le_div_iff₀ (by positivity)] at this
    linarith
  have e2 : a * ℓ ≤ 1 / 2 := by
    have : ℓ ≤ 1 / (2 * a) := (min_le_right _ _).trans (min_le_left _ _)
    rw [le_div_iff₀ (by positivity)] at this
    show a * ℓ ≤ 1 / 2
    linarith
  have e3 : 32 * ℓ * Lz ^ 2 < c * R ^ 2 := by
    have : ℓ ≤ c * R ^ 2 / (64 * Lz ^ 2) := (min_le_right _ _).trans (min_le_right _ _)
    rw [le_div_iff₀ (by positivity)] at this
    have : 0 < c * R ^ 2 := by positivity
    show 32 * ℓ * Lz ^ 2 < c * R ^ 2
    nlinarith
  refine ⟨R, ℓ, a * ℓ ^ 2 / 400, hR, le_rfl, hℓ, e1, e2, e3, by positivity, by ring, ?_⟩
  nlinarith

/-- The weight lower bounds on the closed cylinder and on its annulus (TeX 2600–2606). -/
theorem factor_lower {ψ : E n → ℝ} {lam : E n →L[ℝ] ℝ} {ν x₀ : E n}
    {rs Lψ L c a ℓ δ R Lz m b tS : ℝ}
    (hlip : ∀ x ∈ ball x₀ rs, |ψ x| ≤ Lψ * ‖x - x₀‖) (hLL : Lψ ≤ L)
    (hm : m / 4 < rs) (ha0 : 0 < a) (ha : a * L ^ 2 = c) (hδ : 400 * δ = a * ℓ ^ 2)
    (haℓ : a * ℓ ≤ 1 / 2) (hLz : 1 + ‖lam‖ * ‖ν‖ ≤ Lz) (hLz0 : 0 < Lz) (hc : 0 < c)
    (hR : 0 < R) (hℓz : 32 * ℓ * Lz ^ 2 < c * R ^ 2) (htS : tS ≤ ℓ) {x : E n}
    (hx : x ∈ closedBall x₀ (m / 4) ∩ {x | -ℓ ≤ ψ x ∧ ψ x ≤ b ∧ ‖zt lam ν x₀ x‖ ≤ R}) :
    -ℓ + 400 * δ ≤ ψ x + c * ‖x - x₀‖ ^ 2 ∧
      ((tS ≤ ψ x ∨ R / 4 ≤ ‖zt lam ν x₀ x‖) → tS ≤ ψ x + c * ‖x - x₀‖ ^ 2) := by
  obtain ⟨hxb, h1, -, -⟩ := hx
  rw [mem_closedBall, dist_eq_norm] at hxb
  have hxr : x ∈ ball x₀ rs := by rw [mem_ball, dist_eq_norm]; linarith
  have hcd : 0 ≤ c * ‖x - x₀‖ ^ 2 := by positivity
  refine ⟨gap_x ha0 ha ((hlip x hxr).trans (mul_le_mul_of_nonneg_right hLL (norm_nonneg _)))
    h1 hδ haℓ, ?_⟩
  rintro (h | h)
  · linarith
  · have hz := (h.trans (norm_zt_le lam ν x₀ x)).trans
      (mul_le_mul_of_nonneg_right hLz (norm_nonneg _))
    have := gap_z hLz0 hc hz hR hℓz
    linarith

end LocalCalderon.Thm21.PG
