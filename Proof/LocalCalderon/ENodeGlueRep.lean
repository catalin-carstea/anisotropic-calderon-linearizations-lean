module
public import Proof.LocalCalderon.ENodeGlue
import Mathlib
import Proof.LocalCalderon.CollarBG

@[expose] public section
noncomputable section
namespace LocalCalderon.Thm21.Geom
open Set MeasureTheory Filter TopologicalSpace
open scoped ContDiff Topology ENNReal
open LocalCalderon.Thm21
variable {n : ℕ}

/-- Algebraic rearrangement of a one-value representation when its two terms are integrable. -/
theorem enode_one_value_algebra (R G : E n → ℂ) (v : E n → ℂ) (g vy : ℂ)
    (hG : Integrable (fun w => R w * G w)) (hv : Integrable (fun w => R w * v w)) :
    (∫ w, R w * G w) = (∫ w, R w * v w) / vy * g +
      ∫ w, R w * (G w - g * v w / vy) := by
  have hi : Integrable (fun w => R w * (g * v w / vy)) := by
    have h := (hv.mul_const (g / vy))
    convert h using 1 <;> funext w <;> ring
  have he : (fun w => R w * (g * v w / vy)) = (fun w => (R w * v w) * (g / vy)) := by
    funext w; ring
  simp only [mul_sub, integral_sub hG hi, he, integral_mul_const]
  ring

/-- The intermediate radius is uniformly small throughout the collar for large orders. -/
theorem enode_z_uniform_small : ∃ m₀ : ℕ, ∀ m ≥ m₀, ∀ s ∈ Ioc (0 : ℝ) 1,
    ∀ (C : Collar n), ∀ y ∈ C.Y, C.z m s y ≤ 1 / 360 := by
  obtain ⟨m₀, hm₀, hscale⟩ := BG.scale_m0
  refine ⟨m₀, fun m hm s hs C y hy => ?_⟩
  have ht : C.t y ≤ 1 / 16 := by
    have hy' : |C.ψ y| ≤ 3 * C.t₀ := (by rw [C.Y_def] at hy; exact hy.2.2)
    have hψ := (abs_le.mp hy').2
    have hsmall := C.t₀_small
    simp only [Collar.t]
    linarith
  have hw0 := RadiusAux.wS_pos s (C.t y) hs.1
  have hw1 := BG.wS_le_W0 hs.1 hs.2 ht
  have h := hscale m hm (wS s (C.t y)) hw0 hw1
  have hm36 : (36 : ℝ) ≤ m := by exact_mod_cast hm₀.trans hm
  have hz0 : 0 ≤ (wS s (C.t y) ^ m) ^ (1 / 18 : ℝ) := Real.rpow_nonneg (by positivity) _
  have hW := BG.W0_lt_one
  have hz : (wS s (C.t y) ^ m) ^ (1 / 18 : ℝ) ≤ 1 / 360 := by nlinarith
  simpa [Collar.z, BG.Collar_r_eq C hs.1] using hz

/-- At large order the commutator annulus lies strictly inside the intermediate scale. -/
theorem enode_annulus_separation : ∃ m₀ : ℕ, ∀ m ≥ m₀, ∀ s ∈ Ioc (0 : ℝ) 1,
    ∀ (C : Collar n), ∀ y ∈ C.Y, 3 * C.r m s y ≤ C.z m s y / 2 := by
  obtain ⟨m₀, hm₀⟩ := enode_z_uniform_small (n := n)
  refine ⟨m₀, fun m hm s hs C y hy => ?_⟩
  have hr : 0 ≤ C.r m s y := (BG.Collar_r_pos C hs.1 y).le
  have hz0 : 0 ≤ C.z m s y := Real.rpow_nonneg hr _
  have hz1 := hm₀ m hm s hs C y hy
  have hzpow : (C.z m s y) ^ (18 : ℕ) = C.r m s y := by
    unfold Collar.z
    rw [← Real.rpow_natCast, ← Real.rpow_mul hr]
    norm_num
  have hpow : (C.z m s y) ^ (18 : ℕ) ≤ (C.z m s y) ^ (2 : ℕ) :=
    pow_le_pow_of_le_one hz0 (by linarith) (by norm_num)
  have hsmall : 0 ≤ C.z m s y * (1 - 6 * C.z m s y) :=
    mul_nonneg hz0 (by linarith)
  rw [hzpow] at hpow
  nlinarith

/-- The annulus and intermediate region have no points in common. -/
theorem enode_annulus_disjoint_mid : ∃ m₀ : ℕ, ∀ m ≥ m₀, ∀ s ∈ Ioc (0 : ℝ) 1,
    ∀ (C : Collar n), ∀ y ∈ C.Y, ∀ x ∈ C.ann m s y, (x, y) ∉ C.midP m s := by
  obtain ⟨m₀, hm₀⟩ := enode_annulus_separation (n := n)
  refine ⟨m₀, fun m hm s hs C y hy x hx hmid => ?_⟩
  have hle : ENNReal.ofReal (3 * C.r m s y) ≤ ENNReal.ofReal (C.z m s y / 2) :=
    ENNReal.ofReal_le_ofReal (hm₀ m hm s hs C y hy)
  exact (not_lt_of_ge (le_trans hx.2.le hle)) hmid.2.1

end LocalCalderon.Thm21.Geom
