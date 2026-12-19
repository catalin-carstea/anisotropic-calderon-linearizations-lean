module

public import Proof.LocalCalderon.CollarCurvCalc
public import Proof.LocalCalderon.CollarCurvJet
import Mathlib

/-! # Calculus helpers for the radial part of `short_radial`

A second-order Taylor bound on an interval, conservation of the coordinate speed along a
coordinate geodesic, a bound for the Christoffel contraction, and the second derivative of a
function along a curve. -/

@[expose] public section
noncomputable section
namespace LocalCalderon.Thm21.Geom.D4X
open Set Filter Topology
open scoped ContDiff
open LocalCalderon.Thm21 LocalCalderon.Thm21.Geom.D1
variable {n : ℕ}

/-- Second-order Taylor bound on an interval ending at `τ`. -/
theorem taylor_left {f f' f'' : ℝ → ℝ} {a τ M : ℝ} (haτ : a ≤ τ)
    (hf : ∀ t ∈ Icc a τ, HasDerivAt f (f' t) t)
    (hf' : ∀ t ∈ Icc a τ, HasDerivAt f' (f'' t) t)
    (hM : ∀ t ∈ Icc a τ, |f'' t| ≤ M) :
    |f τ - f a - (τ - a) * f' τ| ≤ M * (τ - a) ^ 2 := by
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM τ ⟨haτ, le_rfl⟩)
  have hlip : ∀ t ∈ Icc a τ, |f' t - f' τ| ≤ M * (τ - a) := by
    intro t ht
    have h := norm_image_sub_le_of_norm_deriv_le_segment' (f := f') (f' := f'')
      (a := t) (b := τ) (C := M)
      (fun x hx => (hf' x ⟨ht.1.trans hx.1, hx.2⟩).hasDerivWithinAt)
      (fun x hx => hM x ⟨ht.1.trans hx.1, hx.2.le⟩) τ ⟨ht.2, le_rfl⟩
    rw [Real.norm_eq_abs, abs_sub_comm] at h
    exact h.trans (mul_le_mul_of_nonneg_left (by linarith [ht.1]) hM0)
  let g : ℝ → ℝ := fun t => f t - t * f' τ
  have hg := norm_image_sub_le_of_norm_deriv_le_segment' (f := g)
      (f' := fun t => f' t - f' τ) (a := a) (b := τ) (C := M * (τ - a))
      (fun x hx => by
        have h2 : HasDerivAt g (f' x - 1 * f' τ) x :=
          (hf x hx).sub ((hasDerivAt_id' x).mul_const (f' τ))
        rw [one_mul] at h2
        exact h2.hasDerivWithinAt)
      (fun x hx => by rw [Real.norm_eq_abs]; exact hlip x ⟨hx.1, hx.2.le⟩) τ ⟨haτ, le_rfl⟩
  rw [Real.norm_eq_abs] at hg
  have e : g τ - g a = f τ - f a - (τ - a) * f' τ := by simp only [g]; ring
  rw [e] at hg
  calc _ ≤ M * (τ - a) * (τ - a) := hg
    _ = M * (τ - a) ^ 2 := by ring

theorem gIn_neg_left (G : MetricField n) (x U V : E n) : gIn G x (-U) V = -gIn G x U V := by
  unfold gIn gInner
  simp [Finset.sum_neg_distrib]

theorem gIn_neg_right (G : MetricField n) (x U V : E n) : gIn G x U (-V) = -gIn G x U V := by
  unfold gIn gInner
  simp [Finset.sum_neg_distrib]

/-- Conservation of the coordinate speed along a coordinate geodesic. -/
theorem speed_hasDerivAt (G : MetricField n) {c : ℝ → E n} {t : ℝ}
    (hG : ∀ a b, DifferentiableAt ℝ (fun z => G z a b) (c t))
    (hdet : (G (c t)).det ≠ 0)
    (hsym : ∀ᶠ z in 𝓝 (c t), (G z).transpose = G z)
    (hc : ContDiffAt ℝ 2 c t)
    (hgeo : deriv (deriv c) t + chr G (c t) (deriv c t) (deriv c t) = 0) :
    HasDerivAt (fun s => gIn G (c s) (deriv c s) (deriv c s)) 0 t := by
  set v := deriv c t with hv
  set a := deriv (deriv c) t with ha'
  have hc1 : HasDerivAt c v t := (hc.differentiableAt (by norm_num)).hasDerivAt
  have hd : DifferentiableAt ℝ (deriv c) t :=
    ((hc.fderiv_right (m := 1) (by norm_num)).clm_apply contDiffAt_const).differentiableAt
      (by norm_num)
  have hc2 : HasDerivAt (deriv c) a t := hd.hasDerivAt
  have hgij : ∀ i j, HasDerivAt (fun s => G (c s) i j)
      (fderiv ℝ (fun z => G z i j) (c t) v) t :=
    fun i j => (hG i j).hasFDerivAt.comp_hasDerivAt t hc1
  have hvi : ∀ i, HasDerivAt (fun s => deriv c s i) (a i) t := fun i =>
    (EuclideanSpace.proj i : E n →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt t hc2
  have hsum : HasDerivAt (fun s => gIn G (c s) (deriv c s) (deriv c s))
      (∑ i, ∑ j, (fderiv ℝ (fun z => G z i j) (c t) v * v i * v j +
        G (c t) i j * a i * v j + G (c t) i j * v i * a j)) t := by
    unfold gIn gInner
    apply HasDerivAt.fun_sum; intro i _
    apply HasDerivAt.fun_sum; intro j _
    have := ((hgij i j).mul (hvi i)).mul (hvi j)
    convert this using 1
    simp only [Pi.mul_apply, ← hv]; ring
  convert hsum using 1
  have hcompat := cc_metric_compat G (c t) hdet hsym v v v
  have ha : a = -chr G (c t) v v := eq_neg_of_add_eq_zero_left hgeo
  have e1 : ∑ i, ∑ j, (fderiv ℝ (fun z => G z i j) (c t) v * v i * v j +
        G (c t) i j * a i * v j + G (c t) i j * v i * a j) =
      ccDG G (c t) v v v + gIn G (c t) a v + gIn G (c t) v a := by
    unfold ccDG gIn gInner
    simp only [cc_fderiv_apply, Finset.sum_add_distrib, Finset.sum_mul]
    congr 2
    symm
    rw [cc_sum_comm3]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
      Finset.sum_congr rfl fun k _ => by ring
  rw [e1, ha, gIn_neg_left, gIn_neg_right, hcompat]
  ring

/-- Size of the Christoffel contraction. -/
theorem chr_norm_le (G : MetricField n) (x U V : E n) {Γ : ℝ}
    (hΓ : ∀ k i j, |christoffel G x k i j| ≤ Γ) :
    ‖chr G x U V‖ ≤ n * (n * (n * Γ)) * ‖U‖ * ‖V‖ := by
  unfold chr
  refine (norm_sum_le _ _).trans ?_
  have hk : ∀ k : Fin n, ‖(∑ i, ∑ j, christoffel G x k i j * U i * V j) • (axis k : E n)‖ ≤
      n * (n * Γ) * ‖U‖ * ‖V‖ := by
    intro k
    have hΓ0 : 0 ≤ Γ := (abs_nonneg _).trans (hΓ k k k)
    rw [norm_smul, show ‖(axis k : E n)‖ = 1 by simp [axis], mul_one, Real.norm_eq_abs]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have hi : ∀ i : Fin n, |∑ j, christoffel G x k i j * U i * V j| ≤ n * Γ * ‖U‖ * ‖V‖ := by
      intro i
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      have hj : ∀ j : Fin n, |christoffel G x k i j * U i * V j| ≤ Γ * ‖U‖ * ‖V‖ := by
        intro j
        rw [abs_mul, abs_mul]
        exact mul_le_mul (mul_le_mul (hΓ k i j) (cc_abs_apply_le U i) (abs_nonneg _) hΓ0)
          (cc_abs_apply_le V j) (abs_nonneg _) (by positivity)
      refine (Finset.sum_le_sum fun j _ => hj j).trans ?_
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      ring_nf; rfl
    refine (Finset.sum_le_sum fun i _ => hi i).trans ?_
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring_nf; rfl
  refine (Finset.sum_le_sum fun k _ => hk k).trans ?_
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring_nf; rfl

/-- Second derivative of a function along a curve. -/
theorem comp_two {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {Φ : X → ℝ} {γ γ' : ℝ → X} {γ'' : X} {t : ℝ}
    (hΦ : ContDiffAt ℝ 2 Φ (γ t)) (hγ : HasDerivAt γ (γ' t) t) (hγ' : HasDerivAt γ' γ'' t) :
    HasDerivAt (fun s => fderiv ℝ Φ (γ s) (γ' s))
      (fderiv ℝ (fderiv ℝ Φ) (γ t) (γ' t) (γ' t) + fderiv ℝ Φ (γ t) γ'') t := by
  have hd : DifferentiableAt ℝ (fderiv ℝ Φ) (γ t) :=
    (hΦ.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have h1 : HasDerivAt (fun s => fderiv ℝ Φ (γ s)) (fderiv ℝ (fderiv ℝ Φ) (γ t) (γ' t)) t :=
    hd.hasFDerivAt.comp_hasDerivAt t hγ
  exact h1.clm_apply hγ'

theorem comp_two_bound {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (Φ : X → ℝ) (p w w' : X) :
    |fderiv ℝ (fderiv ℝ Φ) p w w + fderiv ℝ Φ p w'| ≤
      ‖iteratedFDeriv ℝ 2 Φ p‖ * ‖w‖ ^ 2 + ‖iteratedFDeriv ℝ 1 Φ p‖ * ‖w'‖ := by
  have e2 : ‖fderiv ℝ (fderiv ℝ Φ) p‖ = ‖iteratedFDeriv ℝ 2 Φ p‖ := by
    rw [← norm_iteratedFDeriv_one (fderiv ℝ Φ), norm_iteratedFDeriv_fderiv]
  have e1 : ‖fderiv ℝ Φ p‖ = ‖iteratedFDeriv ℝ 1 Φ p‖ := (norm_iteratedFDeriv_one Φ).symm
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [← Real.norm_eq_abs, ← e2]
    calc ‖fderiv ℝ (fderiv ℝ Φ) p w w‖ ≤ ‖fderiv ℝ (fderiv ℝ Φ) p w‖ * ‖w‖ :=
          ContinuousLinearMap.le_opNorm _ _
      _ ≤ ‖fderiv ℝ (fderiv ℝ Φ) p‖ * ‖w‖ * ‖w‖ := by
          gcongr; exact ContinuousLinearMap.le_opNorm _ _
      _ = _ := by ring
  · rw [← Real.norm_eq_abs, ← e1]
    exact ContinuousLinearMap.le_opNorm _ _

end LocalCalderon.Thm21.Geom.D4X
