module

public import Proof.LocalCalderon.ENodeC8MetricScale
import Mathlib

@[expose] public section
noncomputable section
namespace LocalCalderon.Thm21.Geom.C8
open Set Filter Topology Metric
open scoped ContDiff
open LocalCalderon.Thm21

variable {n : ℕ}

/-- The rescaled height difference measured from the lower endpoint. -/
def heightAtScale (f : E n → ℝ) (a : E n) (r : ℝ) (z : E n) : ℝ :=
  if r = 0 then fderiv ℝ f a z else (f (GB.affine a r z) - f a) / r

theorem heightAtScale_continuous_zero {f : E n → ℝ} (hf : ContDiff ℝ ∞ f) (a₀ z₀ : E n) :
    ContinuousAt (fun p : (E n × ℝ) × E n => heightAtScale f p.1.1 p.1.2 p.2)
      ((a₀,0),z₀) := by
  let lam := fderiv ℝ f a₀
  have hS : HasStrictFDerivAt f lam a₀ :=
    hf.contDiffAt.hasStrictFDerivAt ((hf.differentiable (by simp)) a₀).hasFDerivAt (by simp)
  let α : (E n × ℝ) × E n → E n := fun p => GB.affine p.1.1 p.1.2 p.2
  have hα : Continuous α := by unfold α GB.affine; fun_prop
  have hα₀ : α ((a₀,0),z₀) = a₀ := by simp [α, GB.affine]
  have hpair : Tendsto (fun p : (E n × ℝ) × E n => (α p, p.1.1)) (𝓝 ((a₀,0),z₀)) (𝓝 (a₀,a₀)) := by
    have hc : Continuous (fun p : (E n × ℝ) × E n => (α p, p.1.1)) := by fun_prop
    simpa only [hα₀] using hc.tendsto ((a₀,0),z₀)
  rw [ContinuousAt, Metric.tendsto_nhds]
  intro ε hε
  let K := ‖z₀‖ + 1
  have hK : 0 < K := by positivity
  have hδ : 0 < ε / (2 * K) := by positivity
  have hbound := hpair.eventually (hS.isLittleO.bound hδ)
  have hnear : ∀ᶠ p : (E n × ℝ) × E n in 𝓝 ((a₀,0),z₀), ‖p.2‖ < K := by
    exact (continuous_snd.norm.continuousAt).eventually_lt continuousAt_const (by dsimp [K]; linarith)
  have hlin : ∀ᶠ p : (E n × ℝ) × E n in 𝓝 ((a₀,0),z₀), ‖lam p.2 - lam z₀‖ < ε / 2 := by
    have hc := (lam.continuous.comp continuous_snd).sub
      (continuous_const : Continuous fun _ : (E n × ℝ) × E n => lam z₀)
    exact hc.norm.continuousAt.eventually_lt continuousAt_const (by simpa using half_pos hε)
  have hzero : ∀ᶠ p : (E n × ℝ) × E n in 𝓝 ((a₀,0),z₀),
      ‖fderiv ℝ f p.1.1 p.2 - lam z₀‖ < ε := by
    have hc := ((hf.continuous_fderiv (by simp)).comp (continuous_fst.comp continuous_fst)).clm_apply
      (continuous_snd : Continuous (fun p : (E n × ℝ) × E n => p.2))
    exact (hc.sub continuous_const).norm.continuousAt.eventually_lt continuousAt_const (by simpa [lam] using hε)
  filter_upwards [hbound, hnear, hlin, hzero] with p hp hz hlam hz₀
  dsimp [heightAtScale]
  rw [dist_eq_norm]
  rcases eq_or_ne p.1.2 0 with hr | hr
  · simpa [hr] using hz₀
  · simp only [hr, if_false]
    have hdif : α p - p.1.1 = p.1.2 • p.2 := by simp [α, GB.affine]
    change ‖f (α p) - f p.1.1 - lam (α p - p.1.1)‖ ≤
      ε / (2 * K) * ‖α p - p.1.1‖ at hp
    rw [hdif, map_smul, smul_eq_mul, norm_smul] at hp
    have hsplit : (f (α p) - f p.1.1) / p.1.2 - lam p.2 =
        (f (α p) - f p.1.1 - p.1.2 * lam p.2) / p.1.2 := by field_simp
    have hb₁ : ‖(f (α p) - f p.1.1) / p.1.2 - lam p.2‖ < ε / 2 := by
      rw [hsplit, norm_div, div_lt_iff₀ (norm_pos_iff.mpr hr)]
      calc
        _ ≤ ε / (2 * K) * (‖p.1.2‖ * ‖p.2‖) := hp
        _ < ε / (2 * K) * (‖p.1.2‖ * K) :=
          mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_left hz (norm_pos_iff.mpr hr)) hδ
        _ = ε / 2 * ‖p.1.2‖ := by field_simp
    change ‖(f (α p) - f p.1.1) / p.1.2 - lam z₀‖ < ε
    rw [← sub_add_sub_cancel ((f (α p) - f p.1.1) / p.1.2) (lam p.2) (lam z₀)]
    exact (norm_add_le _ _).trans_lt (by linarith)

end LocalCalderon.Thm21.Geom.C8
