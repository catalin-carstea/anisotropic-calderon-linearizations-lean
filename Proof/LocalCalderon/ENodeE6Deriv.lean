module
public import Proof.LocalCalderon.ENodeE6Alg
import Mathlib

/-! # E6 (iii): the weak differential equation `d_A a = 0` from the second and first differences. -/

@[expose] public section
noncomputable section
namespace LocalCalderon.Thm21.Geom
open Set MeasureTheory Filter TopologicalSpace
open scoped ContDiff Topology ENNReal
open LocalCalderon.Thm21
set_option linter.unusedVariables false
variable {n : ℕ}

namespace ENodeE6
namespace Core
variable {L₁ L₂ : Op n} {Ω : Opens (E n)} {V : Set (E n)} {Jf b₀ a₀ : E n → ℂ}

theorem weak_deriv (h : Core L₁ L₂ Ω V Jf b₀ a₀)
    (hE0 : ∀ φ, Tst V φ → ∫ x, Gint L₁ L₂ Jf b₀ a₀ (fun _ => (1 : ℂ)) φ x = 0)
    (hE1 : ∀ j φ, Tst V φ → ∫ x, Gint L₁ L₂ Jf b₀ a₀ (fun z => lin j z) φ x = 0)
    (hba : ∀ᵐ x ∂(volume : Measure (E n)), x ∈ V → b₀ x = a₀ x)
    (hsym : ∀ x ∈ Ω, ∀ i j, L₁.a x i j = L₁.a x j i)
    (Ad : E n → Fin n → ℂ) (hAdc : ∀ i, ContinuousOn (fun x => Ad x i) Ω)
    (hAd : ∀ x j, L₁.b x j - L₂.b x j = -(2 * Complex.I) * ∑ i, L₁.a x i j * Ad x i)
    (Dinv : E n → Fin n → Fin n → ℂ) (hDinv : ∀ i j, ContDiffOn ℝ ∞ (fun x => Dinv x i j) Ω)
    (hDI : ∀ x ∈ Ω, ∀ k l, ∑ j, L₁.a x k j * Dinv x j l = if k = l then 1 else 0)
    (l : Fin n) {ψ : E n → ℂ} (hψ : Tst V ψ) :
    ∫ x, a₀ x * d1 ψ l x = Complex.I * ∫ x, a₀ x * (ψ x * Ad x l) := by
  have hψΩ : tsupport ψ ⊆ Ω := hψ.2.2.trans h.hVΩ
  have hK : IsCompact (tsupport ψ) := hψ.2.1
  have hKV : tsupport ψ ⊆ V := hψ.2.2
  have hzψ : ∀ z ∉ tsupport ψ, ψ z = 0 := fun z hz => image_eq_zero_of_notMem_tsupport hz
  -- the test functions `φ j`
  set φ : Fin n → E n → ℂ := fun j z => Dinv z j l * ψ z with hφdef
  have hφT : ∀ j, Tst V (φ j) := fun j =>
    ⟨contDiff_ts_mul Ω.isOpen (hDinv j l) hψ.1 hψΩ, hψ.2.1.mul_left,
      (tsupport_mul_subset_right (f := fun z => Dinv z j l) (g := ψ)).trans hψ.2.2⟩
  have hφsupp : ∀ j, tsupport (φ j) ⊆ tsupport ψ := fun j =>
    tsupport_mul_subset_right (f := fun z => Dinv z j l) (g := ψ)
  have hφz : ∀ j, ∀ z ∉ tsupport ψ, φ j z = 0 := fun j z hz => by simp [φ, hzψ z hz]
  -- the combinations `T j`
  set T : Fin n → E n → ℂ := fun j x =>
    2 * (∑ k, d1 (fun z => L₁.a z j k * φ j z) k x) + (L₁.b x j - L₂.b x j) * φ j x with hT
  have hu : ∀ j i k, ContDiff ℝ ∞ (fun z => L₁.a z i k * φ j z) := fun j i k =>
    (contDiff_coeffs L₁ h.hL₁ (hφT j).1 ((hφT j).2.2.trans h.hVΩ)).1 i k
  have hTz : ∀ j, ∀ x ∉ tsupport ψ, T j x = 0 := by
    intro j x hx
    have hx' : x ∉ tsupport (φ j) := fun hh => hx (hφsupp j hh)
    simp only [hT]
    have : ∀ k, d1 (fun z => L₁.a z j k * φ j z) k x = 0 := fun k =>
      d1_eq_zero_off (isClosed_tsupport ψ) (fun z hz => by simp [hφz j z hz]) hx k
    simp [this, hφz j x hx]
  have hTc : ∀ j, ContinuousOn (T j) (tsupport ψ) := by
    intro j
    have h1 : Continuous (fun x => 2 * ∑ k, d1 (fun z => L₁.a z j k * φ j z) k x) :=
      continuous_const.mul (continuous_finsetSum _ fun k _ =>
        continuous_d1 ((hu j j k).of_le (by simp)) k)
    have h2 : ContinuousOn (fun x => (L₁.b x j - L₂.b x j) * φ j x) (tsupport ψ) :=
      (((h.hL₁.2.1 j).continuousOn.mono (hψΩ)).sub
        ((h.hL₂.2.1 j).continuousOn.mono hψΩ)).mul (hφT j).1.continuous.continuousOn
    exact h1.continuousOn.add h2
  have hTint : ∀ j, Integrable (fun x => a₀ x * T j x) := fun j =>
    integrable_mul_cont hK (h.ha _ hKV hK) (hTc j) (hTz j)
  -- Step 1: each `∫ a₀ T j = 0`
  have hTj : ∀ j, ∫ x, a₀ x * T j x = 0 := by
    intro j
    have h1 := h.first_diff hE0 hE1 j (hφT j)
    rw [← h1]
    refine integral_congr_ae ?_
    filter_upwards [hba] with x hx
    by_cases hxV : x ∈ V
    · have hxΩ : x ∈ (Ω : Set (E n)) := h.hVΩ hxV
      have e := Nf_lin_symm L₁ hsym ((hφsupp j).trans hψΩ) j x
      rw [e, hx hxV]
      simp only [hT]
      ring
    · have hx1 : x ∉ tsupport ψ := fun hh => hxV (hKV hh)
      have hx2 : x ∉ tsupport (φ j) := fun hh => hx1 (hφsupp j hh)
      rw [hTz j x hx1, Nf_lin_eq_zero_off L₁ h.hL₁ (hφT j).1 ((hφsupp j).trans hψΩ) j hx2,
        hφz j x hx1]
      simp
  -- Step 2: the pointwise sum identity
  have hsum : ∀ x, ∑ j, T j x = 2 * d1 ψ l x - 2 * Complex.I * (Ad x l * ψ x) := by
    intro x
    by_cases hx : x ∈ tsupport ψ
    · have hxΩ : x ∈ (Ω : Set (E n)) := hψΩ hx
      have hfun : ∀ k, (fun z => ∑ j, L₁.a z j k * φ j z) = fun z => (if k = l then (1:ℂ) else 0) * ψ z := by
        intro k; funext z
        by_cases hz : z ∈ (Ω : Set (E n))
        · have := hDI z hz k l
          simp only [φ]
          calc ∑ j, L₁.a z j k * (Dinv z j l * ψ z)
              = (∑ j, L₁.a z k j * Dinv z j l) * ψ z := by
                rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun j _ => ?_
                rw [hsym z hz j k]; ring
            _ = _ := by rw [this]
        · have : z ∉ tsupport ψ := fun hh => hz (hψΩ hh)
          simp [φ, hzψ z this]
      have h1 : ∑ j, ∑ k, d1 (fun z => L₁.a z j k * φ j z) k x = d1 ψ l x := by
        rw [Finset.sum_comm]
        have : ∀ k, ∑ j, d1 (fun z => L₁.a z j k * φ j z) k x =
            d1 (fun z => (if k = l then (1:ℂ) else 0) * ψ z) k x := by
          intro k
          rw [← d1_finsetSum Finset.univ (fun j => (hu j j k).differentiable (by simp)) k x]
          rw [← hfun k]
        simp_rw [this]
        have : ∀ k, d1 (fun z => (if k = l then (1:ℂ) else 0) * ψ z) k x =
            if k = l then d1 ψ k x else 0 := by
          intro k
          by_cases hk : k = l
          · simp [hk]
          · simp [hk, d1]
        simp_rw [this]
        simp
      have h2 : ∑ j, (L₁.b x j - L₂.b x j) * φ j x = -(2 * Complex.I) * (Ad x l * ψ x) := by
        simp_rw [hAd x]
        have := fun i => hDI x hxΩ i l
        calc ∑ j, -(2 * Complex.I) * (∑ i, L₁.a x i j * Ad x i) * φ j x
            = -(2 * Complex.I) * ∑ i, Ad x i * ψ x * ∑ j, L₁.a x i j * Dinv x j l := by
              simp only [φ, Finset.mul_sum, Finset.sum_mul]
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
              ring
          _ = _ := by
              simp_rw [this]; simp [mul_comm, mul_left_comm, mul_assoc]
      simp only [hT, Finset.sum_add_distrib, ← Finset.mul_sum, h1, h2]
      ring
    · rw [Finset.sum_eq_zero fun j _ => hTz j x hx]
      have : ∀ i, d1 ψ i x = 0 := fun i =>
        d1_eq_zero_off (isClosed_tsupport ψ) (fun z hz => hzψ z hz) hx i
      simp [this, hzψ x hx]
  -- Step 3: conclude
  have hi1 : Integrable (fun x => a₀ x * d1 ψ l x) :=
    integrable_mul_cont hK (h.ha _ hKV hK) (continuous_d1 (hψ.1.of_le (by simp)) l).continuousOn
      (fun x hx => by simp [d1_eq_zero_off (isClosed_tsupport ψ) (fun z hz => hzψ z hz) hx l])
  have hi2 : Integrable (fun x => a₀ x * (Ad x l * ψ x)) :=
    integrable_mul_cont hK (h.ha _ hKV hK)
      (((hAdc l).mono hψΩ).mul hψ.1.continuous.continuousOn)
      (fun x hx => by simp [hzψ x hx])
  have hz := integral_finsetSum Finset.univ (fun j _ => hTint j)
  simp_rw [hTj] at hz
  simp only [Finset.sum_const_zero] at hz
  have hz2 : ∫ x, a₀ x * (2 * d1 ψ l x - 2 * Complex.I * (Ad x l * ψ x)) = 0 := by
    rw [← hz]; refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only [← Finset.mul_sum, hsum x]
  have : ∀ x, a₀ x * (2 * d1 ψ l x - 2 * Complex.I * (Ad x l * ψ x)) =
      2 * (a₀ x * d1 ψ l x) - 2 * Complex.I * (a₀ x * (Ad x l * ψ x)) := fun x => by ring
  simp_rw [this] at hz2
  rw [integral_sub (hi1.const_mul 2) (hi2.const_mul _), integral_const_mul, integral_const_mul] at hz2
  have e : ∀ x, a₀ x * (ψ x * Ad x l) = a₀ x * (Ad x l * ψ x) := fun x => by ring
  simp_rw [e]
  linear_combination hz2 / 2

end Core
end ENodeE6

end LocalCalderon.Thm21.Geom
