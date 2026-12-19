module

public import Proof.LocalCalderon.GlobalN1StretchedLayer
public import Proof.LocalCalderon.GlobalN1StretchedTaylor
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic

public section
noncomputable section

namespace LocalCalderon.GlobalN1

open Set MeasureTheory Filter
open scoped Topology ContDiff
open CalderonPatch.BoundaryLayer

variable {d : ℕ}

theorem integral_exp_factorial_moment (r : ℕ) {c : ℝ} (hc : 0 < c) :
    (∫ s : ℝ in Ioi 0, (s : ℂ)^r / r.factorial * (Real.exp (-c * s) : ℂ)) =
      ((c : ℂ) ^ (r + 1))⁻¹ := by
  have he := Real.integral_rpow_mul_exp_neg_mul_Ioi
    (a := (r : ℝ) + 1) (by positivity) hc
  simp only [add_sub_cancel_right, Real.rpow_natCast, Real.Gamma_nat_eq_factorial,
    ← neg_mul] at he
  have hcast := congrArg Complex.ofReal he
  rw [← integral_complex_ofReal] at hcast
  have hleft :
      (∫ s : ℝ in Ioi 0, (s : ℂ)^r / r.factorial * (Real.exp (-c * s) : ℂ)) =
        (r.factorial : ℂ)⁻¹ * ∫ s : ℝ in Ioi 0, (↑(s ^ r * Real.exp (-c * s)) : ℂ) := by
    rw [← integral_const_mul]
    apply setIntegral_congr_fun measurableSet_Ioi
    intro s _
    push_cast
    ring
  rw [hleft, hcast]
  rw [show (r : ℝ) + 1 = ((r + 1 : ℕ) : ℝ) by push_cast; rfl, Real.rpow_natCast]
  push_cast
  rw [one_div, inv_pow]
  field_simp [Nat.factorial_ne_zero]

@[expose] def normalLayerJetLimit (ξ : Fin d → ℝ) (a : E d → ℂ) (ρ : E d → ℝ)
    (i : Option (Fin (d + 1))) (z : E d) : ℂ :=
  i.elim 1 (leadingLayerDirection ξ (ρ z)) * a z

@[expose] def stretchScalar (F : E d × ℝ → ℂ) (r k : ℕ) (p : E d × ℝ) : ℂ :=
  ((reciprocalFrequency k : ℂ)^r)⁻¹ * F (p.1, reciprocalFrequency k * p.2)

/-- Integrate one Taylor-scaled coefficient against two phase-free jet components. -/
theorem StretchedLayer.tendsto_jetProductMoment
    {ξ ζ : Fin d → ℝ} {a b : E d → ℂ} {ρ σ : E d → ℝ}
    {K : Set (E d)} {R : ℝ} (L : StretchedLayer ξ a ρ K R) (T : StretchedLayer ζ b σ K R)
    (hK : IsCompact K) (i j : Option (Fin (d + 1))) (r : ℕ)
    (F : E d × ℝ → ℂ) (D : E d → ℂ) (hF : Continuous F)
    (hr : ∀ z ∈ K, 0 < ρ z + σ z)
    {C : ℝ} (hC : 0 ≤ C)
    (hbound : ∀ k z, z ∈ K → ∀ s > 0, reciprocalFrequency k * s ≤ R →
      ‖stretchScalar F r k (z, s)‖ ≤ C * s ^ r)
    (hlim : ∀ z ∈ K, ∀ s > 0,
      Tendsto (fun k => stretchScalar F r k (z, s)) atTop
        (𝓝 (((s : ℂ) ^ r / r.factorial) * D z))) :
    let μ := ((volume : Measure (E d)).restrict K).prod (volume.restrict (Ioi (0 : ℝ)))
    let P k (p : E d × ℝ) := stretchScalar F r k p * (L.jet k p i * T.jet k p j)
    (∀ k, Integrable (P k) μ) ∧
    IntegrableOn (fun z => (D z * normalLayerJetLimit ξ a ρ i z *
      normalLayerJetLimit ζ b σ j z) / ((ρ z + σ z : ℝ) : ℂ) ^ (r + 1)) K ∧
    Tendsto (fun k => ∫ p, P k p ∂μ) atTop
      (𝓝 (∫ z in K, (D z * normalLayerJetLimit ξ a ρ i z *
        normalLayerJetLimit ζ b σ j z) / ((ρ z + σ z : ℝ) : ℂ) ^ (r + 1))) := by
  dsimp only
  let F₀ (p : E d × ℝ) := ((p.2 : ℂ) ^ r / r.factorial) * D p.1
  let eL (p : E d × ℝ) : ℂ := Real.exp (-ρ p.1 * p.2)
  let eT (p : E d × ℝ) : ℂ := Real.exp (-σ p.1 * p.2)
  let P₀ (p : E d × ℝ) :=
    (normalLayerJetLimit ξ a ρ i p.1 * eL p) * (normalLayerJetLimit ζ b σ j p.1 * eT p)
  let P (k : ℕ) (p : E d × ℝ) := L.jet k p i * T.jet k p j
  obtain ⟨J, c, hJ, hc, hL⟩ := L.moment_bound r
  obtain ⟨J', c', hJ', hc', hT⟩ := T.moment_bound 0
  have hb k z (hz : z ∈ K) s (hs : 0 < s) : s ^ r * ‖P k (z, s)‖ ≤
      (J * J') * Real.exp (-(c + c') * s) := by
    simp only [P, norm_mul, ← mul_assoc]
    have ht := hT k z hz s hs.le j
    simp only [pow_zero, one_mul] at ht
    calc
      _ ≤ (J * Real.exp (-c * s)) * (J' * Real.exp (-c' * s)) :=
        mul_le_mul (hL k z hz s hs.le i) ht (norm_nonneg _) (by positivity)
      _ = _ := by
        rw [show -(c + c') * s = -c * s + -c' * s by ring, Real.exp_add]
        ring
  have hl k : Measurable (stretchScalar F r k) := by
    unfold stretchScalar
    exact (continuous_const.mul (hF.comp
      (continuous_fst.prodMk (continuous_const.mul continuous_snd)))).measurable
  have hp k : Measurable (P k) := ((L.jet_continuous k i).mul (T.jet_continuous k j)).measurable
  have hz k z (_ : z ∈ K) s (_ : 0 < s) (hs : R < reciprocalFrequency k * s) :
      P k (z, s) = 0 := by
    unfold P
    rw [L.jet_eq_zero_above k z hs, zero_mul]
  have hp0 z (hz : z ∈ K) s (hs : 0 < s) : Tendsto (fun k => P k (z, s)) atTop (𝓝 (P₀ (z, s))) := by
    have h := (L.limit z hz s hs.le i).mul (T.limit z hz s hs.le j)
    unfold P₀ normalLayerJetLimit eL eT
    convert h using 1
    ring
  obtain ⟨hi, hi₀, ht⟩ := tendsto_integral_layer_component hK (stretchScalar F r) P F₀ P₀ r
    hC (mul_nonneg hJ hJ') (add_pos hc hc') hl hp hbound hb hz hlim hp0
  have hterm z (hz : z ∈ K) :
      (∫ s in Ioi (0 : ℝ), F₀ (z, s) * P₀ (z, s)) =
        (D z * normalLayerJetLimit ξ a ρ i z *
          normalLayerJetLimit ζ b σ j z) / ((ρ z + σ z : ℝ) : ℂ) ^ (r + 1) := by
    let c := ρ z + σ z
    let A := D z * normalLayerJetLimit ξ a ρ i z * normalLayerJetLimit ζ b σ j z
    have he : (∫ s in Ioi (0 : ℝ), F₀ (z, s) * P₀ (z, s)) =
        A * ∫ s in Ioi (0 : ℝ), ((s : ℂ)^r / r.factorial) * (Real.exp (-c * s) : ℂ) := by
      rw [← integral_const_mul]
      apply setIntegral_congr_fun measurableSet_Ioi
      intro s _
      have hE : Real.exp (-c * s) = Real.exp (-ρ z * s) * Real.exp (-σ z * s) := by
        rw [← Real.exp_add]
        congr 1
        dsimp [c]
        ring
      simp only [F₀, P₀, eL, eT, A, hE, Complex.ofReal_mul]
      ring
    rw [he, integral_exp_factorial_moment r (hr z hz)]
    rfl
  have hAE := (ae_restrict_mem (μ := (volume : Measure (E d))) hK.measurableSet).mono hterm
  refine ⟨hi, hi₀.integral_prod_left.congr hAE, ht.trans_eq ?_⟩
  congr 1
  exact (integral_prod _ hi₀).trans (integral_congr_ae hAE)


theorem stretchScalar_of_low_jets {K : Set (E d)} (hK : IsCompact K)
    {R : ℝ} (hR : 0 < R) (r : ℕ) {F : E d × ℝ → ℂ} (hF : ContDiff ℝ ∞ F)
    (hvan : ∀ z ∈ K, ∀ j < r, iteratedDeriv j (fun t => F (z, t)) 0 = 0) :
    (∀ z ∈ K, ∀ s > 0, Tendsto (fun k => stretchScalar F r k (z, s)) atTop
      (𝓝 (((s : ℂ)^r / r.factorial) * iteratedDeriv r (fun t => F (z, t)) 0))) ∧
    (∃ C : ℝ, 0 ≤ C ∧ ∀ k z, z ∈ K → ∀ s > 0, reciprocalFrequency k * s ≤ R →
      ‖stretchScalar F r k (z, s)‖ ≤ C * s ^ r) := by
  have hc : ContinuousOn (fun p : E d × ℝ => iteratedDeriv r (fun t => F (p.1, t)) p.2)
      (K ×ˢ Icc 0 R) := by
    apply ((contDiffOn_iteratedFDeriv_repeat isOpen_univ hF.contDiffOn
      ((0 : E d), (1 : ℝ)) r).continuousOn.mono (subset_univ _)).congr
    intro p hp
    exact iteratedDeriv_slice_eq_iteratedFDeriv isOpen_univ hF.contDiffOn (mem_univ p) r
  obtain ⟨hl, C, hC, hb⟩ := stretched_taylor_convergence hK hR
    (F := fun y t => F (y, t)) (r := r)
    (fun z _ t _ => ((hF.comp (contDiff_const.prodMk contDiff_id)).of_le (by simp)).contDiffAt)
    hc hvan
  have ht : Tendsto reciprocalFrequency atTop (𝓝[>] (0 : ℝ)) :=
    tendsto_nhdsWithin_iff.mpr ⟨tendsto_reciprocalFrequency,
      Eventually.of_forall reciprocalFrequency_pos⟩
  exact ⟨fun z hz s hs => (hl z hz s hs.le).comp ht,
    C, hC, fun k z hz s hs h => hb z hz _ (reciprocalFrequency_pos k) s hs.le h⟩

end LocalCalderon.GlobalN1
