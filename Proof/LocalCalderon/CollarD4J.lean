module

public import Proof.LocalCalderon.CollarD4XJ
import Proof.LocalCalderon.CollarBGUChristoffel
import Proof.LocalCalderon.CollarBGUMetric
import Mathlib

/-! # D4-J: covariant `h ⊕ h` jets of `ℓ` (`D4JStatement`, design/collar/BG-proposal.lean) -/

@[expose] public section
noncomputable section
namespace LocalCalderon.Thm21.Geom
open Set MeasureTheory Filter
open scoped ContDiff Topology ENNReal
open LocalCalderon.Thm21
variable {n : ℕ}

theorem D4X.norm_sq_le_gIn {h k : MetricField n} {y x : E n} {a b Λ : ℝ} (ha : 0 < a)
    (hΛ : 0 < Λ) (hr : D4X.IsRescale h k y a b)
    (hell : ∀ v : E n, Λ⁻¹ * ‖v‖ ^ 2 ≤ gIn k (D4X.aff y b x) v v) (v : E n) :
    ‖v‖ ^ 2 ≤ a ^ 2 * Λ * gIn h x v v := by
  have h1 : gIn h x v v = (a ^ 2)⁻¹ * gIn k (D4X.aff y b x) v v := by
    unfold gIn; rw [D4X.gInner_rescale hr]
  rw [h1]
  have h2 := hell v
  have : a ^ 2 * Λ * ((a ^ 2)⁻¹ * gIn k (D4X.aff y b x) v v) =
      Λ * gIn k (D4X.aff y b x) v v := by field_simp
  rw [this]
  have h3 : Λ * (Λ⁻¹ * ‖v‖ ^ 2) = ‖v‖ ^ 2 := by field_simp
  nlinarith

theorem D4X.norm_le_gNorm {h : MetricField n} {x v : E n} {a Λ : ℝ} (ha : 0 < a)
    (hΛ : 0 < Λ) (H : ‖v‖ ^ 2 ≤ a ^ 2 * Λ * gIn h x v v) :
    ‖v‖ ≤ a * Real.sqrt Λ * gNorm h x v := by
  unfold gNorm
  rw [← Real.sqrt_sq (norm_nonneg v), ← Real.sqrt_sq ha.le, ← Real.sqrt_mul (sq_nonneg _),
    ← Real.sqrt_mul (by positivity)]
  exact Real.sqrt_le_sqrt (by linarith)

/-- D4-J for `k = 1, 2`: covariant `h ⊕ h` jets of `ℓ`. -/
def D4JStatement (n : ℕ) (K : ℕ → ℝ) : Prop :=
    ∃ C₁ : ℝ, ∃ m₀ : ℕ, ∀ m ≥ m₀, ∀ s ∈ Ioc (0 : ℝ) 1, ∀ C : Collar n, C.Bounded K →
      ∀ p ∈ C.Near m s, ∀ U V : E n,
        |fderiv ℝ (C.ell m s) p (U, V)| ≤
            C₁ * (gNorm (C.h m s 0) p.1 U + gNorm (C.h m s 0) p.2 V) ∧
        |prodHess (C.h m s 0) (C.h m s 0) (C.ell m s) p U V| ≤
          C₁ * (C.ell m s p)⁻¹ * (gIn (C.h m s 0) p.1 U U + gIn (C.h m s 0) p.2 V V)

set_option maxHeartbeats 1000000 in
theorem d4J : ∀ K, D4JStatement n K := by
  intro K
  obtain ⟨Λ, B, ρ, Cj, m₀, hΛ, hρ, hρ4, H⟩ := D4X.near_pack (n := n) K
  set ΓB := D1.ccΓB n (BG.jetConstant Λ B)
  set N : ℝ := n * (n * (n * ΓB))
  set D0 : ℝ := Real.sqrt Λ / 4 + |Cj 0| / 16
  refine ⟨Real.sqrt Λ * |Cj 1| + Λ * (|Cj 2| + D0 * |Cj 1| * |N|), m₀,
    fun m hm s hs C hC p hp U V => ?_⟩
  obtain ⟨-, G, hξρ, hdB0, B1, -, hgerm⟩ := H m hm s hs C hC p hp
  set a := C.r m s p.2
  set b := D4X.bS K C m s p.2
  set k := D4X.kS K C m s p.2
  set h := C.h m s 0
  set ξ := D4X.aff p.2 b p.1
  have ha : 0 < a := G.a_pos
  have hb : 0 < b := G.b_pos
  have hr : D4X.IsRescale h k p.2 a b := D4X.isRescale_kS K C m s p.2 ha.ne' hb.ne'
  have hξ1 : ξ ∈ Metric.ball (0 : E n) 1 :=
    mem_ball_zero_iff.mpr (hξρ.trans_le (hρ4.trans (by norm_num)))
  have h01 : (0 : E n) ∈ Metric.ball (0 : E n) 1 := Metric.mem_ball_self one_pos
  have hy0 : D4X.aff p.2 b p.2 = 0 := D4X.aff_self _ _
  -- the germ in affine form
  have hLp : b • (p - (p.2, p.2)) = (ξ, 0) := by
    ext <;> simp [ξ, D4X.aff]
  have hgerm' : C.ell m s =ᶠ[𝓝 p] fun q => (a * b)⁻¹ * D4X.dB k (b • (q - (p.2, p.2))) := by
    filter_upwards [hgerm] with q hq
    rw [hq]; rfl
  have hΦ : ContDiffAt ℝ 2 (D4X.dB k) (b • (p - (p.2, p.2))) := by
    rw [hLp]; exact B1.1.of_le (by simp)
  have hJ := D4X.germ_two hΦ hgerm'
  rw [hLp] at hJ
  set dBv := D4X.dB k (ξ, 0)
  have hval : C.ell m s p = (a * b)⁻¹ * dBv := by
    rw [hgerm.self_of_nhds]; simp only [hy0]; rfl
  have hℓ : 0 < C.ell m s p := by rw [hval]; positivity
  have hdBv : dBv = a * b * C.ell m s p := by rw [hval]; field_simp
  -- jets of `dB`
  have hI1 : ‖iteratedFDeriv ℝ 1 (D4X.dB k) (ξ, 0)‖ ≤ |Cj 1| := by
    have := B1.2.1 1 le_rfl
    simp only [Nat.cast_one, sub_self, zpow_zero, mul_one] at this
    exact this.trans (le_abs_self _)
  have hI2 : ‖iteratedFDeriv ℝ 2 (D4X.dB k) (ξ, 0)‖ ≤ |Cj 2| * dBv⁻¹ := by
    have := B1.2.1 2 (by norm_num)
    have e : (1 - ((2 : ℕ) : ℤ)) = -1 := by norm_num
    rw [e, zpow_neg_one] at this
    exact this.trans (mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity))
  -- `dB ≤ D0`
  have hD0 : dBv ≤ D0 := by
    have h3 := B1.2.2.1
    simp only [sub_zero] at h3
    have hg : gNorm k 0 ξ ≤ Real.sqrt Λ * ‖ξ‖ := by
      unfold gNorm
      rw [← Real.sqrt_sq (norm_nonneg ξ), ← Real.sqrt_mul hΛ.le]
      exact Real.sqrt_le_sqrt (G.ell 0 h01 ξ).2
    have hξ4 : ‖ξ‖ ≤ 1 / 4 := hξρ.le.trans hρ4
    have h5 : Cj 0 * ‖ξ‖ ^ 2 ≤ |Cj 0| / 16 := by
      have : ‖ξ‖ ^ 2 ≤ 1 / 16 := by nlinarith [norm_nonneg ξ]
      calc Cj 0 * ‖ξ‖ ^ 2 ≤ |Cj 0| * ‖ξ‖ ^ 2 :=
            mul_le_mul_of_nonneg_right (le_abs_self _) (sq_nonneg _)
        _ ≤ |Cj 0| * (1 / 16) := mul_le_mul_of_nonneg_left this (abs_nonneg _)
        _ = _ := by ring
    have h6 : Real.sqrt Λ * ‖ξ‖ ≤ Real.sqrt Λ / 4 := by
      have := mul_le_mul_of_nonneg_left hξ4 (Real.sqrt_nonneg Λ); linarith
    have := (abs_le.mp h3).2
    simp only [D0]; linarith
  -- Euclidean norms against `h`
  have hellx : ∀ v : E n, Λ⁻¹ * ‖v‖ ^ 2 ≤ gIn k (D4X.aff p.2 b p.1) v v :=
    fun v => (G.ell ξ hξ1 v).1
  have helly : ∀ v : E n, Λ⁻¹ * ‖v‖ ^ 2 ≤ gIn k (D4X.aff p.2 b p.2) v v := by
    intro v; rw [hy0]; exact (G.ell 0 h01 v).1
  have hU2 := D4X.norm_sq_le_gIn ha hΛ hr hellx U
  have hV2 := D4X.norm_sq_le_gIn ha hΛ hr helly V
  have hU1 := D4X.norm_le_gNorm ha hΛ hU2
  have hV1 := D4X.norm_le_gNorm ha hΛ hV2
  have hw : ‖((U, V) : P n)‖ ≤ ‖U‖ + ‖V‖ := by
    rw [Prod.norm_mk]; exact max_le_add_of_nonneg (norm_nonneg _) (norm_nonneg _)
  have hw2 : ‖((U, V) : P n)‖ ^ 2 ≤ ‖U‖ ^ 2 + ‖V‖ ^ 2 := by
    rw [Prod.norm_mk]
    rcases le_total ‖U‖ ‖V‖ with hh | hh
    · rw [max_eq_right hh]; nlinarith [sq_nonneg ‖U‖]
    · rw [max_eq_left hh]; nlinarith [sq_nonneg ‖V‖]
  constructor
  · -- first derivative
    rw [(hJ (U, V)).1]
    have e : (a * b)⁻¹ * b = a⁻¹ := by field_simp
    rw [e, abs_mul, abs_of_pos (inv_pos.mpr ha)]
    have h1 : |fderiv ℝ (D4X.dB k) (ξ, 0) (U, V)| ≤ |Cj 1| * (‖U‖ + ‖V‖) := by
      rw [← Real.norm_eq_abs]
      refine ((fderiv ℝ (D4X.dB k) (ξ, 0)).le_opNorm _).trans ?_
      rw [← norm_iteratedFDeriv_one]
      exact mul_le_mul hI1 hw (norm_nonneg _) (abs_nonneg _)
    have h2 : ‖U‖ + ‖V‖ ≤ a * Real.sqrt Λ * (gNorm h p.1 U + gNorm h p.2 V) := by
      linarith
    have hg0 : 0 ≤ gNorm h p.1 U + gNorm h p.2 V := by
      unfold gNorm; positivity
    calc a⁻¹ * |fderiv ℝ (D4X.dB k) (ξ, 0) (U, V)|
        ≤ a⁻¹ * (|Cj 1| * (a * Real.sqrt Λ * (gNorm h p.1 U + gNorm h p.2 V))) := by
          gcongr; exact h1.trans (mul_le_mul_of_nonneg_left h2 (abs_nonneg _))
      _ = Real.sqrt Λ * |Cj 1| * (gNorm h p.1 U + gNorm h p.2 V) := by field_simp
      _ ≤ _ := by
          gcongr
          have : 0 ≤ Λ * (|Cj 2| + D0 * |Cj 1| * |N|) := by
            have : 0 ≤ D0 := by simp only [D0]; positivity
            positivity
          linarith
  · -- the product Hessian
    have hdiff : ∀ x ∈ Metric.ball (0 : E n) 1, ∀ i l,
        DifferentiableAt ℝ (fun z => k z i l) x := fun x hx i l =>
      ((G.smooth i l).contDiffAt (Metric.isOpen_ball.mem_nhds hx)).differentiableAt (by simp)
    have hcx : chr h p.1 U U = b • chr k ξ U U := by
      have := D4X.chr_rescale ha.ne' hb.ne' hr (x := p.1) (hdiff ξ hξ1) (b • U) U
      rw [smul_smul, inv_mul_cancel₀ hb.ne', one_smul] at this
      rw [this, D4X.chr_smul_left]
    have hcy : chr h p.2 V V = b • chr k 0 V V := by
      have hd0 : ∀ i l, DifferentiableAt ℝ (fun z => k z i l) (D4X.aff p.2 b p.2) := by
        rw [hy0]; exact hdiff 0 h01
      have := D4X.chr_rescale ha.ne' hb.ne' hr (x := p.2) hd0 (b • V) V
      rw [smul_smul, inv_mul_cancel₀ hb.ne', one_smul, hy0] at this
      rw [this, D4X.chr_smul_left]
    set w'' : P n := (chr k ξ U U, chr k 0 V V) with hw''def
    have hpair : ((chr h p.1 U U, chr h p.2 V V) : P n) = b • w'' := by
      rw [hcx, hcy]; rfl
    have hΓ : ∀ x ∈ Metric.ball (0 : E n) 1, ∀ k' i j, |christoffel k x k' i j| ≤ ΓB :=
      fun x hx k' i j => (BG.christoffel_bounds Λ B hΛ k G.smooth G.symm
        (fun ξ hξ v => (G.ell ξ hξ v).1) G.jets hx k' i j i).1
    have hw'' : ‖-w''‖ ≤ |N| * (‖U‖ ^ 2 + ‖V‖ ^ 2) := by
      rw [norm_neg, hw''def, Prod.norm_mk]
      have h1 := D4X.chr_norm_le k ξ U U (hΓ ξ hξ1)
      have h2 := D4X.chr_norm_le k 0 V V (hΓ 0 h01)
      have hN : N ≤ |N| := le_abs_self N
      refine (max_le_add_of_nonneg (norm_nonneg _) (norm_nonneg _)).trans ?_
      have e1 : N * ‖U‖ * ‖U‖ ≤ |N| * ‖U‖ ^ 2 := by
        rw [mul_assoc, ← sq]; exact mul_le_mul_of_nonneg_right hN (sq_nonneg _)
      have e2 : N * ‖V‖ * ‖V‖ ≤ |N| * ‖V‖ ^ 2 := by
        rw [mul_assoc, ← sq]; exact mul_le_mul_of_nonneg_right hN (sq_nonneg _)
      have : (n : ℝ) * (n * (n * ΓB)) = N := rfl
      rw [this] at h1 h2
      nlinarith
    unfold prodHess
    rw [(hJ (U, V)).2, hpair, (hJ (b • w'')).1, map_smul, smul_eq_mul]
    have hcb := D4X.comp_two_bound (D4X.dB k) (ξ, 0) (U, V) (-w'')
    rw [map_neg] at hcb
    set X := fderiv ℝ (fderiv ℝ (D4X.dB k)) (ξ, 0) (U, V) (U, V)
    set Y := fderiv ℝ (D4X.dB k) (ξ, 0) w''
    set S := ‖U‖ ^ 2 + ‖V‖ ^ 2
    have e : (a * b)⁻¹ * b * b * X - (a * b)⁻¹ * b * (b * Y) = a⁻¹ * b * (X + -Y) := by
      field_simp; ring
    rw [e, abs_mul, abs_of_pos (by positivity : 0 < a⁻¹ * b)]
    have hS0 : 0 ≤ S := by positivity
    have hT : |X + -Y| ≤ |Cj 2| * dBv⁻¹ * S + |Cj 1| * (|N| * S) :=
      hcb.trans (add_le_add (mul_le_mul hI2 hw2 (sq_nonneg _) (by positivity))
        (mul_le_mul hI1 hw'' (norm_nonneg _) (abs_nonneg _)))
    have hS : S ≤ a ^ 2 * (Λ * (gIn h p.1 U U + gIn h p.2 V V)) := by
      simp only [S]; nlinarith
    have hD0' : 0 ≤ D0 := by simp only [D0]; positivity
    have k1 : a⁻¹ * b * dBv⁻¹ = (a ^ 2 * C.ell m s p)⁻¹ := by
      rw [hdBv]; field_simp
    have k2 : a⁻¹ * b = dBv * (a ^ 2 * C.ell m s p)⁻¹ := by
      rw [hdBv]; field_simp
    have hq : 0 < (a ^ 2 * C.ell m s p)⁻¹ := by positivity
    have hgg : 0 ≤ gIn h p.1 U U + gIn h p.2 V V := by
      have : 0 ≤ a ^ 2 * (Λ * (gIn h p.1 U U + gIn h p.2 V V)) := hS0.trans hS
      have h3 : 0 < a ^ 2 * Λ := by positivity
      nlinarith
    calc a⁻¹ * b * |X + -Y|
        ≤ a⁻¹ * b * (|Cj 2| * dBv⁻¹ * S + |Cj 1| * (|N| * S)) := by gcongr
      _ = (a ^ 2 * C.ell m s p)⁻¹ * (|Cj 2| * S + dBv * (|Cj 1| * |N|) * S) := by
          have : a⁻¹ * b * (|Cj 2| * dBv⁻¹ * S + |Cj 1| * (|N| * S)) =
              (a⁻¹ * b * dBv⁻¹) * (|Cj 2| * S) + (a⁻¹ * b) * (|Cj 1| * (|N| * S)) := by ring
          rw [this, k1, k2]; ring
      _ ≤ (a ^ 2 * C.ell m s p)⁻¹ * ((|Cj 2| + D0 * |Cj 1| * |N|) * S) := by
          gcongr
          have : dBv * (|Cj 1| * |N|) * S ≤ D0 * (|Cj 1| * |N|) * S := by gcongr
          nlinarith
      _ ≤ (a ^ 2 * C.ell m s p)⁻¹ * ((|Cj 2| + D0 * |Cj 1| * |N|) *
            (a ^ 2 * (Λ * (gIn h p.1 U U + gIn h p.2 V V)))) := by gcongr
      _ = Λ * (|Cj 2| + D0 * |Cj 1| * |N|) * (C.ell m s p)⁻¹ *
            (gIn h p.1 U U + gIn h p.2 V V) := by field_simp
      _ ≤ _ := by
          gcongr
          have : 0 ≤ Real.sqrt Λ * |Cj 1| := by positivity
          linarith

end LocalCalderon.Thm21.Geom
