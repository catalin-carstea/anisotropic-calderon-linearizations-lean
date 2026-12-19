module

public import Proof.LocalCalderon.CollarD5Strict
public import Proof.LocalCalderon.CollarD4Expansions
public import Proof.LocalCalderon.CollarCurvJet
import Proof.LocalCalderon.PropGermStrict
import Proof.LocalCalderon.CollarCurvMetricEnt
import Mathlib

/-! Bounds on the normalized normal and tangent directions from the endpoint eikonal equation. -/

@[expose] public section
noncomputable section
namespace LocalCalderon.Thm21.Geom
open Set LocalCalderon.Thm21 PG D1
open scoped ContDiff Topology
variable {n : ℕ}

theorem rx_fderiv_slice {f : P n → ℝ} {p : P n} (hf : DifferentiableAt ℝ f p) (i : Fin n) :
    rx f p i = d1 (fun x => f (x, p.2)) i p.1 := by
  let a : E n → P n := fun x => (x, p.2)
  have ha : HasFDerivAt a ((ContinuousLinearMap.id ℝ (E n)).prod 0) p.1 :=
    (hasFDerivAt_id p.1).prodMk (hasFDerivAt_const p.2 p.1)
  have hfa : HasFDerivAt (f ∘ a) ((fderiv ℝ f p).comp ((ContinuousLinearMap.id ℝ (E n)).prod 0)) p.1 :=
    hf.hasFDerivAt.comp p.1 ha
  change rx f p i = fderiv ℝ (f ∘ a) p.1 (axis i)
  rw [hfa.fderiv]
  rfl

theorem ry_fderiv_slice {f : P n → ℝ} {p : P n} (hf : DifferentiableAt ℝ f p) (i : Fin n) :
    ry f p i = d1 (fun y => f (p.1, y)) i p.2 := by
  let a : E n → P n := fun y => (p.1, y)
  have ha : HasFDerivAt a ((0 : E n →L[ℝ] E n).prod (ContinuousLinearMap.id ℝ (E n))) p.2 :=
    (hasFDerivAt_const p.1 p.2).prodMk (hasFDerivAt_id p.2)
  have hfa : HasFDerivAt (f ∘ a)
      ((fderiv ℝ f p).comp ((0 : E n →L[ℝ] E n).prod (ContinuousLinearMap.id ℝ (E n)))) p.2 :=
    hf.hasFDerivAt.comp p.2 ha
  change ry f p i = fderiv ℝ (f ∘ a) p.2 (axis i)
  rw [hfa.fderiv]
  rfl

theorem rx_grad_slice {f : P n → ℝ} {p : P n} (hf : DifferentiableAt ℝ f p) (g : MetricField n) :
    grF g p.1 (rx f p) = gradVec g (fun x => f (x, p.2)) p.1 := by
  unfold grF gradVec
  simp only [rx_fderiv_slice hf]

theorem ry_grad_slice {f : P n → ℝ} {p : P n} (hf : DifferentiableAt ℝ f p) (g : MetricField n) :
    grF g p.2 (ry f p) = gradVec g (fun y => f (p.1, y)) p.2 := by
  unfold grF gradVec
  simp only [ry_fderiv_slice hf]

theorem gradient_components_nonzero {g : MetricField n} {x : E n} {q : Fin n → ℝ}
    (he : gInner g x (grF g x q) (grF g x q) = 1) : ∃ i, q i ≠ 0 := by
  by_contra! he'
  have hz : q = 0 := funext he'
  rw [hz, grF_eq, Matrix.mulVec_zero] at he
  simp [gInner] at he

/-- A lower ellipticity bound for both rescaled metrics in the original coordinate norm. -/
theorem h_coercive (C : Collar n) {K : ℕ → ℝ} (hC : C.Bounded K) (m : ℕ)
    {s : ℝ} (_hs : 0 < s) (j : Fin 2) {y : E n} (hy : y ∈ C.Ω) (v : E n) :
    (C.r m s y ^ 2 * ccΛ K)⁻¹ * ‖v‖ ^ 2 ≤ gIn (C.h m s j) y v v := by
  unfold Collar.h
  rw [cc_gIn_smul_metric, mul_inv, mul_assoc]
  exact mul_le_mul_of_nonneg_left (cc_g_coercive C hC hy j v) (by positivity)

/-- The eikonal covector in scaled coordinates has entries bounded by
a constant times the reciprocal of the collar radius. -/
theorem ry_entry_bound (C : Collar n) {K : ℕ → ℝ} (hC : C.Bounded K) {m : ℕ}
    {s : ℝ} (hs : 0 < s) {p : P n} (hy : p.2 ∈ C.Ωc)
    {f : P n → ℝ} (hf : DifferentiableAt ℝ f p)
    (he : gInner (C.h m s 0) p.2 (grF (C.h m s 0) p.2 (ry f p))
      (grF (C.h m s 0) p.2 (ry f p)) = 1) (i : Fin n) :
    |ry f p i| ≤ Real.sqrt (ccBK K) * (C.r m s p.2)⁻¹ := by
  have hyΩ := C.Ωc_sub hy
  have hr := cc_r_pos C m hs p.2
  have hB : 0 ≤ ccBK K := (abs_nonneg _).trans ((cc_collar_jet C hC hyΩ 0).2.2.1 i i)
  have hP : (C.h m s 0 p.2).PosDef :=
    (cc_gam_posDef C 0 hyΩ).smul (inv_pos.mpr (pow_pos hr 2))
  have h1 := BG.sq_fderiv_le (C.h m s 0) (fun y => f (p.1,y)) p.2 hP (axis i)
  rw [← ry_grad_slice hf, he, one_mul, ← d1, ← ry_fderiv_slice hf] at h1
  have hnorm : gIn (C.h m s 0) p.2 (axis i) (axis i) = C.h m s 0 p.2 i i := by
    classical
    simp [gIn, gInner, axis, PiLp.single_apply]
  rw [hnorm] at h1
  have h2 := (le_abs_self _).trans (cc_hh_entry C hC (m := m) hs hy i i)
  have H := Real.sqrt_le_sqrt (h1.trans h2)
  rwa [Real.sqrt_sq_eq_abs, ← inv_pow, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (inv_nonneg.mpr hr.le),
    mul_comm] at H

/-- Stability of the squared dual norm under an entrywise inverse-metric error. -/
theorem dual_norm_entry_error {h k : MetricField n} {y : E n} (hh : (h y).PosDef) (hk : (k y).PosDef)
    (q : Fin n → ℝ) {A B : ℝ}
    (ha : ∀ i, |q i| ≤ A) (hb : ∀ i j, |((k y)⁻¹ - (h y)⁻¹) i j| ≤ B) :
    |gInner k y (grF k y q) (grF k y q) - gInner h y (grF h y q) (grF h y q)| ≤
      (n : ℝ) ^ 2 * (B * A ^ 2) := by
  rw [PG.gInner_eq, PG.gInner_eq, G_mulVec_gr hk, G_mulVec_gr hh, dotProduct_comm (grF k y q),
    dotProduct_comm (grF h y q), ← dotProduct_sub, grF_eq, grF_eq, ← Matrix.sub_mulVec]
  simp only [← qf_eq, qf]
  have hterm (i j : Fin n) : |((k y)⁻¹ - (h y)⁻¹) i j * q i * q j| ≤ B * A ^ 2 := by
    simpa only [pow_two, ← mul_assoc] using cc_abs_mul_le (cc_abs_mul_le (hb i j) (ha i)) (ha j)
  simpa only [pow_two, mul_assoc] using (cc_abs_sum_le fun i => cc_abs_sum_le (hterm i))

end LocalCalderon.Thm21.Geom
