module

public import Proof.LocalCalderon.CollarD4XJ
import Proof.LocalCalderon.CollarBGUChristoffel
import Proof.LocalCalderon.CollarBGUMetric
import Mathlib

/-! # D4-J: covariant `h ⊕ h` jets of `ℓ` (`D4JStatement`, design/collar/BG-proposal.lean) -/

@[expose] public section
noncomputable section
namespace LocalCalderon.Thm21.Geom.Energy
open Set MeasureTheory Filter
open scoped ContDiff Topology ENNReal
open LocalCalderon.Thm21
variable {n : ℕ}

private theorem germ_two_vectors {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {f Φ : X → ℝ} {p q₀ : X} {b c : ℝ}
    (hΦ : ContDiffAt ℝ 2 Φ (b • (p - q₀)))
    (hf : f =ᶠ[𝓝 p] fun q => c * Φ (b • (q - q₀))) (v w : X) :
    fderiv ℝ f p w = c * b * fderiv ℝ Φ (b • (p - q₀)) w ∧
      fderiv ℝ (fun q => fderiv ℝ f q w) p v =
        c * b * b * fderiv ℝ (fderiv ℝ Φ) (b • (p - q₀)) v w := by
  let L : X → X := fun q => b • (q - q₀)
  have hLd : ∀ q, HasFDerivAt L (b • ContinuousLinearMap.id ℝ X) q := fun q =>
    ((hasFDerivAt_id q).sub_const q₀).const_smul b
  have hLc : Continuous L := by fun_prop
  have hev : ∀ᶠ z in 𝓝 (L p), DifferentiableAt ℝ Φ z :=
    (hΦ.eventually (by simp)).mono fun z hz => hz.differentiableAt (by norm_num)
  have hev' : ∀ᶠ q in 𝓝 p, DifferentiableAt ℝ Φ (L q) := hLc.continuousAt.eventually hev
  have hF : ∀ q, DifferentiableAt ℝ Φ (L q) →
      fderiv ℝ (fun q => c * Φ (L q)) q w = c * b * fderiv ℝ Φ (L q) w := by
    intro q hq
    have h := (hq.hasFDerivAt.comp q (hLd q)).const_mul c
    rw [show (fun q => c * Φ (L q)) = fun y => c * (Φ ∘ L) y from rfl, h.fderiv]
    simp [smul_eq_mul]
    ring
  have hG : (fun q => fderiv ℝ f q w) =ᶠ[𝓝 p] fun q => c * b * fderiv ℝ Φ (L q) w := by
    filter_upwards [hf.fderiv (𝕜 := ℝ), hev'] with q hq hq'
    rw [hq]
    exact hF q hq'
  refine ⟨by rw [hf.fderiv_eq (𝕜 := ℝ)]; exact hF p hev'.self_of_nhds, ?_⟩
  rw [hG.fderiv_eq]
  have hd2 : DifferentiableAt ℝ (fderiv ℝ Φ) (L p) :=
    (hΦ.fderiv_right (m := 1) le_rfl).differentiableAt (by norm_num)
  have h1 := ((hd2.hasFDerivAt.clm_apply (hasFDerivAt_const w (L p))).comp p (hLd p)).const_mul
    (c * b)
  rw [show (fun q => c * b * fderiv ℝ Φ (L q) w) =
    fun y => c * b * ((fun y => (fderiv ℝ Φ y) w) ∘ L) y from rfl, h1.fderiv]
  simp [L, smul_eq_mul]
  ring


theorem ell_coordinate_jets (K : ℕ → ℝ) :
    ∃ A : ℝ, ∃ m₀ : ℕ, ∀ m ≥ m₀, ∀ s ∈ Ioc (0 : ℝ) 1,
    ∀ C : Collar n, C.Bounded K → ∀ p ∈ C.Near m s,
    let l := C.ell m s
    let r := C.r m s p.2
    ∀ v w : P n,
      |fderiv ℝ l p w| ≤ A * r⁻¹ * ‖w‖ ∧
      |fderiv ℝ (fun q => fderiv ℝ l q w) p v| ≤ A * (l p * r ^ 2)⁻¹ * ‖v‖ * ‖w‖ := by
  obtain ⟨Λ, B, ρ, Cj, m₀, hΛ, hρ, hρ4, H⟩ := D4X.near_pack (n := n) K
  refine ⟨max |Cj 1| |Cj 2|, m₀, ?_⟩
  intro m hm s hs C hC p hp
  dsimp only
  intro v w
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
  have hJ := germ_two_vectors hΦ hgerm' v w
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
  have h1 : |fderiv ℝ (D4X.dB k) (ξ, 0) w| ≤ |Cj 1| * ‖w‖ := by
    rw [← Real.norm_eq_abs]
    exact ((fderiv ℝ (D4X.dB k) (ξ, 0)).le_opNorm _).trans
      (mul_le_mul_of_nonneg_right (by rwa [← norm_iteratedFDeriv_one]) (norm_nonneg _))
  have hnorm : ‖fderiv ℝ (fderiv ℝ (D4X.dB k)) (ξ, 0)‖ ≤ |Cj 2| * dBv⁻¹ := by
    rw [← norm_iteratedFDeriv_one (fderiv ℝ (D4X.dB k)), norm_iteratedFDeriv_fderiv]
    exact hI2
  have h2 : |fderiv ℝ (fderiv ℝ (D4X.dB k)) (ξ, 0) v w| ≤ |Cj 2| * dBv⁻¹ * ‖v‖ * ‖w‖ := by
    rw [← Real.norm_eq_abs]
    exact ((fderiv ℝ (fderiv ℝ (D4X.dB k)) (ξ, 0) v).le_opNorm w).trans
      (mul_le_mul_of_nonneg_right
        (((fderiv ℝ (fderiv ℝ (D4X.dB k)) (ξ, 0)).le_opNorm v).trans
          (mul_le_mul_of_nonneg_right hnorm (norm_nonneg _))) (norm_nonneg _))
  constructor
  · rw [hJ.1, abs_mul, abs_of_pos (by positivity : 0 < (a * b)⁻¹ * b)]
    calc
      _ ≤ (a * b)⁻¹ * b * (|Cj 1| * ‖w‖) := by gcongr
      _ = |Cj 1| * a⁻¹ * ‖w‖ := by field_simp
      _ ≤ _ := by gcongr; exact le_max_left _ _
  · rw [hJ.2, abs_mul, abs_of_pos (by positivity : 0 < (a * b)⁻¹ * b * b)]
    calc
      _ ≤ (a * b)⁻¹ * b * b * (|Cj 2| * dBv⁻¹ * ‖v‖ * ‖w‖) := by gcongr
      _ = |Cj 2| * (C.ell m s p * a ^ 2)⁻¹ * ‖v‖ * ‖w‖ := by
        rw [hdBv]
        field_simp
      _ ≤ _ := by gcongr; exact le_max_right _ _

end LocalCalderon.Thm21.Geom.Energy
