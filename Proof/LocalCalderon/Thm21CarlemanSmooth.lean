module

public import Proof.LocalCalderon.Thm21CarlemanWeight
import Mathlib

/-! The smooth, real-valued Carleman estimate for the weight `e^{τψ}`, given a pointwise
coercivity condition (`hgradE`, `hzeroE`) on the compact set `K`.

Assembly adapted from `Proof/LocalCalderon/CarlemanGain.lean` (Leanflow-v2 paper
`anisotropic-calderon-linearizations`). -/

@[expose] public section

noncomputable section
open MeasureTheory
open scoped ContDiff
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
namespace LocalCalderon.Carleman

variable {d : ℕ}

/-- Passing from the conjugated function `v = e^{τψ} w` to `w`. -/
theorem tw_nsq_exp_mul_grad_le {ψ : E d → ℝ} (hψ : ContDiff ℝ ∞ ψ)
    {w : E d → ℝ} (hw : ContDiff ℝ ∞ w) (τ : ℝ) (x : E d) :
    Real.exp (2 * τ * ψ x) * nsq (grad w x) ≤
      2 * nsq (grad (fun y => Real.exp (τ * ψ y) * w y) x) +
        2 * τ ^ 2 * nsq (grad ψ x) * (Real.exp (2 * τ * ψ x) * w x ^ 2) := by
  have hD : ∀ i, pd i (fun y => Real.exp (τ * ψ y) * w y) x =
      Real.exp (τ * ψ x) * (pd i w x + τ * pd i ψ x * w x) := by
    intro i
    have h1 : ContDiff ℝ ∞ (fun y => τ * ψ y) := by fun_prop
    rw [pd_mul h1.exp hw, pd_exp h1, pd_const_mul τ hψ]
    ring
  set e := Real.exp (τ * ψ x) with he
  have he2 : Real.exp (2 * τ * ψ x) = e ^ 2 := by
    rw [he, ← Real.exp_natCast_mul]; congr 1; push_cast; ring
  simp only [nsq, grad, hD, he2]
  have : ∀ i, e ^ 2 * pd i w x ^ 2 ≤
      2 * (e * (pd i w x + τ * pd i ψ x * w x)) ^ 2 +
        2 * τ ^ 2 * pd i ψ x ^ 2 * (e ^ 2 * w x ^ 2) := by
    intro i
    nlinarith [sq_nonneg (e * (pd i w x + τ * pd i ψ x * w x) +
      e * τ * pd i ψ x * w x)]
  calc e ^ 2 * ∑ i, pd i w x ^ 2 = ∑ i, e ^ 2 * pd i w x ^ 2 := by rw [Finset.mul_sum]
    _ ≤ ∑ i, (2 * (e * (pd i w x + τ * pd i ψ x * w x)) ^ 2 +
        2 * τ ^ 2 * pd i ψ x ^ 2 * (e ^ 2 * w x ^ 2)) :=
        Finset.sum_le_sum fun i _ => this i
    _ = _ := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.mul_sum, ← Finset.sum_mul,
          ← Finset.mul_sum, ← Finset.mul_sum]

/-- **Smooth Carleman estimate for the weight `e^{τψ}`** under pointwise coercivity of the
gradient form `E1 + 4 μ quad + 2 c (b·ξ)²` and of `2 P - 4 μ N` on `K`. -/
theorem carleman_smooth_weight_with_bounds {a : Fin d → Fin d → E d → ℝ} (ha : ∀ i k, ContDiff ℝ ∞ (a i k))
    (hsymm : ∀ i k, a i k = a k i) {ψ μ : E d → ℝ} (hψ : ContDiff ℝ ∞ ψ)
    (hμ : ContDiff ℝ ∞ μ) {K : Set (E d)} (hK : IsCompact K) {c m1 n1 : ℝ} (hc : 0 ≤ c)
    (hm1 : 0 < m1) (hn1 : 0 < n1)
    (hgradE : ∀ x ∈ K, ∀ ξ : Fin d → ℝ, m1 * nsq ξ ≤ E1 a ψ x ξ + 4 * μ x * quad a x ξ +
      2 * c * (∑ j, bv a ψ j x * ξ j) ^ 2)
    (hzeroE : ∀ x ∈ K, n1 ≤ 2 * Pf a ψ x - 4 * μ x * Nf a ψ x)     {M₁ M₂ G : ℝ}
    (hM₁ : ∀ x ∈ K, |Lop a (divV (bv a ψ)) x + Lop a (fun z => 2 * μ z) x +
      c * divV (bv a ψ) x ^ 2| ≤ M₁)
    (hM₂ : ∀ x ∈ K, |4 * μ x ^ 2| ≤ M₂)
    (hG : ∀ x ∈ K, |nsq (grad ψ x)| ≤ G) :
    let C := max (2 / m1) (2 * (1 + 2 * |G|) / n1)
    let τ₀ := max (max 1 c) (4 * (|M₁| + |M₂|) / n1 + 1)
    0 < C ∧ ∀ τ ≥ τ₀, ∀ w : E d → ℝ, ContDiff ℝ ∞ w → tsupport w ⊆ K →
      τ ^ 3 * (∫ x, Real.exp (2 * τ * ψ x) * w x ^ 2) +
        τ * (∫ x, Real.exp (2 * τ * ψ x) * nsq (grad w x)) ≤
      C * ∫ x, Real.exp (2 * τ * ψ x) * Lop a w x ^ 2 := by
  have hB := contDiff_bv ha hψ
  have hμ2 : ContDiff ℝ ∞ (fun z => 2 * μ z) := by fun_prop
  set M := |M₁| + |M₂| with hM
  have hM0 : 0 ≤ M := by positivity
  set C := max (2 / m1) (2 * (1 + 2 * |G|) / n1) with hC
  have hC1 : 2 / m1 ≤ C := le_max_left _ _
  have hC2 : 2 * (1 + 2 * |G|) / n1 ≤ C := le_max_right _ _
  have hCpos : 0 < C := lt_of_lt_of_le (by positivity) hC1
  refine ⟨hCpos, ?_⟩
  intro τ hτ w hw hws
  have hτ1 : 1 ≤ τ := (le_max_left _ _).trans ((le_max_left _ _).trans hτ)
  have hτc : c ≤ τ := (le_max_right _ _).trans ((le_max_left _ _).trans hτ)
  have hτM : 4 * M / n1 + 1 ≤ τ := (le_max_right _ _).trans hτ
  have hτ0 : 0 < τ := by linarith
  have hετ : c / τ * τ = c := div_mul_cancel₀ _ hτ0.ne'
  have hε0 : 0 ≤ c / τ := by positivity
  have hε1 : c / τ ≤ 1 := (div_le_one hτ0).2 hτc
  have hq : ContDiff ℝ ∞ (fun z => τ ^ 2 * Nf a ψ z) := by fun_prop
  have hθ : ContDiff ℝ ∞ (fun z => τ * (2 * μ z)) := by fun_prop
  have hX : ∀ j, ContDiff ℝ ∞ (fun z => τ * bv a ψ j z) := fun j => by
    have := hB j; fun_prop
  have hkey := carleman_of_pointwise_eps ha hsymm hψ hX hq hθ τ 1 (c / τ) (τ * m1)
    (τ ^ 3 * (n1 / 2)) (tw_X_eq ha hψ τ) (tw_q_eq ha hψ τ) zero_le_one le_rfl hε0 hε1 hK
    (fun x hx ξ => by
      rw [tw_grad_coeff ha hψ τ x ξ]
      have h1 := hgradE x hx ξ
      have h2 : (∑ j, τ * bv a ψ j x * ξ j) = τ * ∑ j, bv a ψ j x * ξ j := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
      rw [h2]
      have h3 : c / τ * (2 * (τ * ∑ j, bv a ψ j x * ξ j) ^ 2) =
          τ * (2 * c * (∑ j, bv a ψ j x * ξ j) ^ 2) := by
        field_simp
      rw [h3]
      nlinarith [mul_le_mul_of_nonneg_left h1 hτ0.le])
    (fun x hx => by
      rw [tw_zero_coeff ha hψ τ x]
      have e1 := hn1
      have h1 := hzeroE x hx
      have h2 := (abs_le.1 (hM₁ x hx)).2
      have h3 := (abs_le.1 (hM₂ x hx)).2
      have h4 := (abs_le.1 (hM₁ x hx)).1
      have hLθ : Lop a (fun z => τ * (2 * μ z)) x = τ * Lop a (fun z => 2 * μ z) x :=
        Lop_smul ha hμ2 τ x
      have hdivX : divV (fun j z => τ * bv a ψ j z) = fun z => τ * divV (bv a ψ) z :=
        divV_smul hB τ
      rw [hLθ, hdivX]
      simp only []
      have hM1 : M₁ ≤ M := (le_abs_self _).trans (by rw [hM]; linarith [abs_nonneg M₂])
      have hM2 : M₂ ≤ M := (le_abs_self _).trans (by rw [hM]; linarith [abs_nonneg M₁])
      have hM1' : -M ≤ M₁ * 0 + (-M) := by linarith
      -- the expression
      have hexp : 2 * τ ^ 3 * Pf a ψ x - τ * Lop a (divV (bv a ψ)) x -
          1 * (τ * Lop a (fun z => 2 * μ z) x) - 2 * 1 * (τ * (2 * μ x)) * (τ ^ 2 * Nf a ψ x) -
          1 * (τ * (2 * μ x)) ^ 2 - c / τ * (τ * divV (bv a ψ) x) ^ 2 =
          τ ^ 3 * (2 * Pf a ψ x - 4 * μ x * Nf a ψ x) - τ ^ 2 * (4 * μ x ^ 2) -
            τ * (Lop a (divV (bv a ψ)) x + Lop a (fun z => 2 * μ z) x +
              c * divV (bv a ψ) x ^ 2) := by
        field_simp
        ring
      rw [hexp]
      have hτ2 : τ ≤ τ ^ 2 := by nlinarith
      have hA : τ ^ 3 * n1 ≤ τ ^ 3 * (2 * Pf a ψ x - 4 * μ x * Nf a ψ x) :=
        mul_le_mul_of_nonneg_left h1 (by positivity)
      have hB1 : τ ^ 2 * (4 * μ x ^ 2) ≤ τ ^ 2 * M := mul_le_mul_of_nonneg_left
        (h3.trans hM2) (by positivity)
      have hB2 : τ * (Lop a (divV (bv a ψ)) x + Lop a (fun z => 2 * μ z) x +
          c * divV (bv a ψ) x ^ 2) ≤ τ * M :=
        mul_le_mul_of_nonneg_left (h2.trans hM1) hτ0.le
      have hτn : 4 * M ≤ τ * n1 := by
        have := (div_le_iff₀ hn1).1 (by linarith : 4 * M / n1 ≤ τ)
        linarith
      have hτM2 : τ * M ≤ τ ^ 2 * M := mul_le_mul_of_nonneg_right hτ2 hM0
      have : 2 * τ ^ 2 * M ≤ τ ^ 3 * (n1 / 2) := by
        have : τ ^ 2 * (4 * M) ≤ τ ^ 2 * (τ * n1) := mul_le_mul_of_nonneg_left hτn (by positivity)
        nlinarith
      nlinarith) hw hws
  have hwc : HasCompactSupport w := IsCompact.of_isClosed_subset hK (isClosed_tsupport _) hws
  have hwK : ∀ x ∉ K, w x = 0 ∧ ∀ i, pd i w x = 0 := fun x hx =>
    ⟨(vanish_outside (fun h => hx (hws h))).1, (vanish_outside (fun h => hx (hws h))).2.1⟩
  set v : E d → ℝ := fun y => Real.exp (τ * ψ y) * w y with hv_def
  have hτψ : ContDiff ℝ ∞ (fun y => τ * ψ y) := by fun_prop
  have hv : ContDiff ℝ ∞ v := by fun_prop
  have hvc : HasCompactSupport v := hwc.mul_left
  have hnsqi : Integrable (fun x => nsq (grad v x)) := by
    refine integrable_of_vanish (v := v) (contDiff_nsq_grad hv).continuous hvc ?_
    intro x hx
    obtain ⟨-, h1, -⟩ := vanish_outside hx
    have hg : grad v x = 0 := funext h1
    simp [hg, nsq]
  have hIg : 0 ≤ ∫ x, nsq (grad v x) := integral_nonneg fun x => nsq_nonneg _
  have hIw : 0 ≤ ∫ x, Real.exp (2 * τ * ψ x) * w x ^ 2 :=
    integral_nonneg fun x => by positivity
  have hwi : Integrable (fun x => Real.exp (2 * τ * ψ x) * w x ^ 2) := by
    refine integrable_of_vanish (v := w) ?_ hwc ?_
    · fun_prop
    · intro x hx; simp [(vanish_outside hx).1]
  have hgwi : Integrable (fun x => Real.exp (2 * τ * ψ x) * nsq (grad w x)) := by
    refine integrable_of_vanish (v := w) ?_ hwc ?_
    · have h2 := (contDiff_nsq_grad hw).continuous
      have h3 := hψ.continuous
      fun_prop
    · intro x hx
      have hg : grad w x = 0 := funext (vanish_outside hx).2.1
      simp [hg, nsq]
  have hpt : ∀ x, Real.exp (2 * τ * ψ x) * nsq (grad w x) ≤
      2 * nsq (grad v x) + 2 * τ ^ 2 * |G| * (Real.exp (2 * τ * ψ x) * w x ^ 2) := by
    intro x
    by_cases hx : x ∈ K
    · refine (tw_nsq_exp_mul_grad_le hψ hw τ x).trans ?_
      have h1 : nsq (grad ψ x) ≤ |G| := (le_abs_self _).trans ((hG x hx).trans (le_abs_self _))
      have h2 : 0 ≤ Real.exp (2 * τ * ψ x) * w x ^ 2 := by positivity
      have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 (by positivity :
        (0:ℝ) ≤ 2 * τ ^ 2)) h2
      simp only [v]
      linarith
    · obtain ⟨hw0, hw1⟩ := hwK x hx
      have hg : grad w x = 0 := funext hw1
      simp [hg, nsq, hw0]
      positivity
  have hint : ∫ x, Real.exp (2 * τ * ψ x) * nsq (grad w x) ≤
      2 * (∫ x, nsq (grad v x)) + 2 * τ ^ 2 * |G| *
        (∫ x, Real.exp (2 * τ * ψ x) * w x ^ 2) := by
    calc _ ≤ ∫ x, (2 * nsq (grad v x) + 2 * τ ^ 2 * |G| *
          (Real.exp (2 * τ * ψ x) * w x ^ 2)) :=
          integral_mono hgwi ((hnsqi.const_mul _).add (hwi.const_mul _)) hpt
      _ = _ := by
          rw [integral_add (hnsqi.const_mul _) (hwi.const_mul _), integral_const_mul,
            integral_const_mul]
  set Ig := ∫ x, nsq (grad v x)
  set Iw := ∫ x, Real.exp (2 * τ * ψ x) * w x ^ 2
  set Igw := ∫ x, Real.exp (2 * τ * ψ x) * nsq (grad w x)
  set R := ∫ x, Real.exp (2 * τ * ψ x) * Lop a w x ^ 2
  have hC1' : 2 * τ ≤ C * (τ * m1) := by
    have := (div_le_iff₀ hm1).1 hC1
    nlinarith
  have hC2' : (1 + 2 * |G|) * τ ^ 3 ≤ C * (τ ^ 3 * (n1 / 2)) := by
    have := (div_le_iff₀ hn1).1 hC2
    have h3 : 0 ≤ τ ^ 3 := by positivity
    nlinarith
  have hG0 : 0 ≤ |G| := abs_nonneg _
  have hR0 : (0:ℝ) ≤ C := hCpos.le
  calc τ ^ 3 * Iw + τ * Igw ≤ τ ^ 3 * Iw + τ * (2 * Ig + 2 * τ ^ 2 * |G| * Iw) := by gcongr
    _ = 2 * τ * Ig + (1 + 2 * |G|) * τ ^ 3 * Iw := by ring
    _ ≤ C * (τ * m1) * Ig + C * (τ ^ 3 * (n1 / 2)) * Iw := by gcongr
    _ = C * ((τ * m1) * Ig + (τ ^ 3 * (n1 / 2)) * Iw) := by ring
    _ ≤ C * R := mul_le_mul_of_nonneg_left hkey hR0

theorem carleman_smooth_weight {a : Fin d → Fin d → E d → ℝ} (ha : ∀ i k, ContDiff ℝ ∞ (a i k))
    (hsymm : ∀ i k, a i k = a k i) {ψ μ : E d → ℝ} (hψ : ContDiff ℝ ∞ ψ)
    (hμ : ContDiff ℝ ∞ μ) {K : Set (E d)} (hK : IsCompact K) {c m1 n1 : ℝ} (hc : 0 ≤ c)
    (hm1 : 0 < m1) (hn1 : 0 < n1)
    (hgradE : ∀ x ∈ K, ∀ ξ : Fin d → ℝ, m1 * nsq ξ ≤ E1 a ψ x ξ + 4 * μ x * quad a x ξ +
      2 * c * (∑ j, bv a ψ j x * ξ j) ^ 2)
    (hzeroE : ∀ x ∈ K, n1 ≤ 2 * Pf a ψ x - 4 * μ x * Nf a ψ x) :
    ∃ C τ₀ : ℝ, 0 < C ∧ ∀ τ ≥ τ₀, ∀ w : E d → ℝ, ContDiff ℝ ∞ w → tsupport w ⊆ K →
      τ ^ 3 * (∫ x, Real.exp (2 * τ * ψ x) * w x ^ 2) +
        τ * (∫ x, Real.exp (2 * τ * ψ x) * nsq (grad w x)) ≤
      C * ∫ x, Real.exp (2 * τ * ψ x) * Lop a w x ^ 2 := by
  have hB := contDiff_bv ha hψ
  have hdb : ContDiff ℝ ∞ (divV (bv a ψ)) := contDiff_divV hB
  have hμ2 : ContDiff ℝ ∞ (fun z => 2 * μ z) := by fun_prop
  have hRc : Continuous (fun x => Lop a (divV (bv a ψ)) x + Lop a (fun z => 2 * μ z) x +
      c * divV (bv a ψ) x ^ 2) := by
    have h1 := contDiff_Lop ha hdb
    have h2 := contDiff_Lop ha hμ2
    have h3 := hdb
    fun_prop
  have hMc : Continuous (fun x => 4 * μ x ^ 2) := by
    have := hμ.continuous; fun_prop
  obtain ⟨M₁, hM₁⟩ := exists_upper_of_compact hK hRc.continuousOn
  obtain ⟨M₂, hM₂⟩ := exists_upper_of_compact hK hMc.continuousOn
  have hgψ : Continuous (fun x => nsq (grad ψ x)) := (contDiff_nsq_grad hψ).continuous
  obtain ⟨G, hG⟩ := exists_upper_of_compact hK hgψ.continuousOn
  obtain ⟨hC, h⟩ := carleman_smooth_weight_with_bounds ha hsymm hψ hμ hK hc hm1 hn1
    hgradE hzeroE hM₁ hM₂ hG
  exact ⟨_, _, hC, h⟩

end LocalCalderon.Carleman
