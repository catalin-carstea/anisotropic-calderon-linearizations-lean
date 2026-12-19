module

public import Proof.LocalCalderon.CarlemanGain
import Mathlib

/-! Generic-weight Carleman core for `Thm21Carleman`: the integrated identity with the
`ε ‖B v‖²` term retained, and the coefficients for the weight `τ ψ`.

Adapted from `Proof/LocalCalderon/CarlemanIdentity.lean` and `CarlemanWeight.lean`
(Leanflow-v2 paper `anisotropic-calderon-linearizations`). -/

@[expose] public section

noncomputable section
open MeasureTheory
open scoped ContDiff
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
namespace LocalCalderon.Carleman

variable {d : ℕ}

section
variable {a : Fin d → Fin d → (E d) → ℝ} (ha : ∀ i k, ContDiff ℝ ∞ (a i k))
    (hsymm : ∀ i k, a i k = a k i) {X : Fin d → (E d) → ℝ} (hX : ∀ j, ContDiff ℝ ∞ (X j))
    {q θ v : (E d) → ℝ} (hq : ContDiff ℝ ∞ q) (hθ : ContDiff ℝ ∞ θ) (hv : ContDiff ℝ ∞ v)
include ha hsymm hX hq hθ hv

/-- Variant of `integral_Qfun_le` that retains `ε ∫ (B v)²`. -/
theorem integral_Qfun_eps_le (hvc : HasCompactSupport v) {κ ε : ℝ}
    (hκ0 : 0 ≤ κ) (hκ1 : κ ≤ 1) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) :
    Integrable (Qfun a X q θ κ v) ∧ Integrable (fun x => (Bop X v x) ^ 2) ∧
      (∫ x, Qfun a X q θ κ v x) + ε * ∫ x, (Bop X v x) ^ 2 ≤
        ∫ x, (Sop a q v x + Bop X v x) ^ 2 := by
  set G : Fin d → (E d) → ℝ := fun i x => F1 a X q v i x + κ * F2 a θ v i x with hG
  have hGs : ∀ i, ContDiff ℝ ∞ (G i) := fun i =>
    (contDiff_F1 ha hX hq hθ hv i).add (contDiff_const.mul (contDiff_F2 ha hX hq hθ hv i))
  have hGc : ∀ i, HasCompactSupport (G i) := hasCompactSupport_F ha hX hq hθ hv hvc κ
  set H : (E d) → ℝ := fun x => 2 * Sop a q v x * Bop X v x - 2 * κ * θ x * v x * Sop a q v x -
    κ * θ x ^ 2 * (v x * v x) with hH
  have hHQ : ∀ x, H x = Qfun a X q θ κ v x + ∑ i, pd i (G i) x := by
    intro x
    have e1 := identity1 ha hsymm hX hq hv x
    have e2 := identity2 ha hsymm hq hθ hv x
    have hpdG : ∀ i, pd i (G i) x = pd i (F1 a X q v i) x + κ * pd i (F2 a θ v i) x := by
      intro i
      simp only [hG]
      rw [pd_add (contDiff_F1 ha hX hq hθ hv i)
        (contDiff_const.mul (contDiff_F2 ha hX hq hθ hv i)),
        pd_const_mul _ (contDiff_F2 ha hX hq hθ hv i)]
    simp only [hpdG, Finset.sum_add_distrib, ← Finset.mul_sum, hH, Qfun]
    linear_combination e1 + κ * e2
  have hS := contDiff_Sop (q := q) ha hX hq hθ hv
  have hB := contDiff_Bop (a := a) (q := q) ha hX hq hθ hv
  have hHi : Integrable H := by
    apply integrable_of_vanish _ hvc
    · intro x hx
      simp [hH, Sop_vanish ha hX hq hθ hv hx, Bop_vanish ha hX hq hθ hv hx,
        image_eq_zero_of_notMem_tsupport hx]
    · simp only [hH]; fun_prop
  have hSBi : Integrable (fun x => (Sop a q v x + Bop X v x) ^ 2) := by
    apply integrable_of_vanish _ hvc
    · intro x hx
      simp [Sop_vanish ha hX hq hθ hv hx, Bop_vanish ha hX hq hθ hv hx]
    · fun_prop
  have hBi : Integrable (fun x => (Bop X v x) ^ 2) := by
    apply integrable_of_vanish _ hvc
    · intro x hx
      simp [Bop_vanish ha hX hq hθ hv hx]
    · fun_prop
  have hdi : ∀ i, Integrable (pd i (G i)) := fun i =>
    integrable_of_contDiff_hasCompactSupport (contDiff_pd (hGs i)) (hasCompactSupport_pd (hGc i))
  have hQeq : Qfun a X q θ κ v = fun x => H x - ∑ i, pd i (G i) x := by
    funext x; rw [hHQ x]; ring
  have hQi : Integrable (Qfun a X q θ κ v) := by
    rw [hQeq]; exact hHi.sub (integrable_finsetSum _ fun i _ => hdi i)
  refine ⟨hQi, hBi, ?_⟩
  have hint : ∫ x, H x = ∫ x, Qfun a X q θ κ v x := by
    have : ∫ x, ∑ i, pd i (G i) x = 0 := by
      rw [integral_finsetSum _ fun i _ => hdi i]
      simp [integral_pd_eq_zero (hGs _) (hGc _)]
    rw [hQeq, integral_sub hHi (integrable_finsetSum _ fun i _ => hdi i), this, sub_zero]
  rw [← hint, ← integral_const_mul, ← integral_add hHi (hBi.const_mul ε)]
  apply integral_mono (hHi.add (hBi.const_mul ε)) hSBi
  intro x
  simp only [hH, Pi.add_apply]
  nlinarith [mul_nonneg (sub_nonneg.2 hε1) (sq_nonneg (Bop X v x)),
    mul_nonneg (sub_nonneg.2 hκ1) (sq_nonneg (Sop a q v x)),
    mul_nonneg hκ0 (sq_nonneg (Sop a q v x + θ x * v x))]

end

end LocalCalderon.Carleman
