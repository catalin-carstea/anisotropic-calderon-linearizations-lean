module

public import Proof.LocalCalderon.CollarD4XFrame
public import Proof.LocalCalderon.CollarD4XRad
import Proof.LocalCalderon.CollarBGUChristoffel
import Mathlib

/-! # D4-J: covariant jets of `ℓ` from the rescaled germ -/

@[expose] public section
noncomputable section
namespace LocalCalderon.Thm21.Geom.D4X
open LocalCalderon.Thm21 Set Filter Metric
open scoped ContDiff Topology ENNReal
variable {n : ℕ}

theorem chr_smul_left (g : MetricField n) (x V W : E n) (T : ℝ) :
    chr g x (T • V) W = T • chr g x V W := by
  unfold chr
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [smul_smul]
  congr 1
  simp only [PiLp.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

/-- First and second directional derivatives of `q ↦ c Φ(b (q - q₀))`, through a germ. -/
theorem germ_two {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {f Φ : X → ℝ} {p q₀ : X} {b c : ℝ}
    (hΦ : ContDiffAt ℝ 2 Φ (b • (p - q₀)))
    (hf : f =ᶠ[𝓝 p] fun q => c * Φ (b • (q - q₀))) (w : X) :
    fderiv ℝ f p w = c * b * fderiv ℝ Φ (b • (p - q₀)) w ∧
      fderiv ℝ (fun q => fderiv ℝ f q w) p w =
        c * b * b * fderiv ℝ (fderiv ℝ Φ) (b • (p - q₀)) w w := by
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

end LocalCalderon.Thm21.Geom.D4X
