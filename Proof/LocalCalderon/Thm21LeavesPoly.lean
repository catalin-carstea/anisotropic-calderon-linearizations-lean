module

public import Proof.LocalCalderon.Thm21Defs
public import Mathlib

/-! Leaf E5 input of the Theorem 2.1 design: a signed test reproducing values of polynomials of
degree `≤ N` (TeX 1355–1359), by finite-dimensional duality. -/

@[expose] public section
noncomputable section
namespace LocalCalderon.Thm21
open Set MeasureTheory
open scoped ContDiff

variable {n : ℕ}

/-- Smooth functions with topological support in the unit ball. -/
def Bump (n : ℕ) : Submodule ℝ (E n → ℝ) where
  carrier := {η | ContDiff ℝ ∞ η ∧ tsupport η ⊆ Metric.ball 0 1}
  add_mem' := by
    rintro f g ⟨hf, hf'⟩ ⟨hg, hg'⟩
    exact ⟨hf.add hg, (tsupport_add f g).trans (union_subset hf' hg')⟩
  zero_mem' := ⟨(contDiff_const : ContDiff ℝ ∞ fun _ : E n => (0:ℝ)), by simp⟩
  smul_mem' := by
    rintro c f ⟨hf, hf'⟩
    exact ⟨hf.const_smul c, (tsupport_smul_subset_right (fun _ => c) f).trans hf'⟩

theorem poly_cont (P : MvPolynomial (Fin n) ℝ) :
    Continuous fun x : E n => MvPolynomial.eval (fun i => x i) P := by
  have : Continuous fun x : E n => (fun i => x i : Fin n → ℝ) :=
    continuous_pi fun i => (EuclideanSpace.proj i).continuous
  exact (MvPolynomial.continuous_eval P).comp this

theorem bump_integrable {η : E n → ℝ} (hη : η ∈ Bump n) (P : MvPolynomial (Fin n) ℝ) :
    Integrable (fun x => η x * MvPolynomial.eval (fun i => x i) P) := by
  have hcs : HasCompactSupport η :=
    IsCompact.of_isClosed_subset (isCompact_closedBall (0 : E n) 1) (isClosed_tsupport η)
      (hη.2.trans Metric.ball_subset_closedBall)
  exact (hη.1.continuous.mul (poly_cont P)).integrable_of_hasCompactSupport hcs.mul_right

/-- The bump-function pairing with polynomials of degree `≤ N`. -/
def bumpPairing (n N : ℕ) :
    Bump n →ₗ[ℝ] Module.Dual ℝ (MvPolynomial.restrictTotalDegree (Fin n) ℝ N) :=
  LinearMap.mk₂ ℝ (fun (η : Bump n) (P : MvPolynomial.restrictTotalDegree (Fin n) ℝ N) =>
      ∫ x, η.1 x * MvPolynomial.eval (fun i => x i) P.1)
    (fun η₁ η₂ P => by
      simp only [Submodule.coe_add, Pi.add_apply, add_mul]
      exact integral_add (bump_integrable η₁.2 _) (bump_integrable η₂.2 _))
    (fun c η P => by
      simp only [Submodule.coe_smul, Pi.smul_apply, smul_eq_mul, mul_assoc]
      exact integral_const_mul c _)
    (fun η P₁ P₂ => by
      simp only [Submodule.coe_add, map_add, mul_add]
      exact integral_add (bump_integrable η.2 _) (bump_integrable η.2 _))
    (fun c η P => by
      simp only [Submodule.coe_smul, smul_eq_mul]
      rw [← integral_const_mul]
      congr 1; ext x; rw [MvPolynomial.smul_eval]; ring)

theorem polynomial_zero_of_pairing_zero (N : ℕ) (P : MvPolynomial (Fin n) ℝ)
    (h : ∀ η ∈ Bump n, ∫ x, η x * MvPolynomial.eval (fun i => x i) P = 0) : P = 0 := by
  have hloc : LocallyIntegrableOn (fun x : E n => MvPolynomial.eval (fun i => x i) P)
      (Metric.ball 0 1) volume :=
    (poly_cont P).continuousOn.locallyIntegrableOn Metric.isOpen_ball.measurableSet
  have hae := Metric.isOpen_ball.ae_eq_zero_of_integral_contDiff_smul_eq_zero hloc
    (fun g hg _ hsupp => by simpa using h g ⟨hg, hsupp⟩)
  have hae' : (fun x : E n => MvPolynomial.eval (fun i => x i) P) =ᵐ[volume.restrict (Metric.ball 0 1)] 0 := by
    rw [Filter.EventuallyEq, ae_restrict_iff' Metric.isOpen_ball.measurableSet]
    filter_upwards [hae] with x hx hxb using hx hxb
  have heq := Measure.eqOn_open_of_ae_eq hae' Metric.isOpen_ball (poly_cont P).continuousOn
    continuousOn_const
  -- vanish on a box inside the ball
  set ε : ℝ := 1 / (n + 1) with hε
  have hεpos : 0 < ε := by positivity
  refine MvPolynomial.funext_set (fun _ => Set.Ioo (-ε) ε) (fun _ => Set.Ioo_infinite (by linarith)) ?_
  intro x hx
  have hxb : (WithLp.toLp 2 x : E n) ∈ Metric.ball (0 : E n) 1 := by
    rw [mem_ball_zero_iff, EuclideanSpace.norm_eq]
    rw [Real.sqrt_lt' one_pos]
    have : ∀ i, ‖(WithLp.toLp 2 x : E n) i‖ ^ 2 ≤ ε ^ 2 := fun i => by
      have := hx i (mem_univ _)
      simp only [PiLp.toLp_apply, Real.norm_eq_abs, sq_abs]
      exact sq_le_sq' this.1.le this.2.le
    calc ∑ i, ‖(WithLp.toLp 2 x : E n) i‖ ^ 2 ≤ ∑ _i : Fin n, ε ^ 2 := Finset.sum_le_sum fun i _ => this i
      _ = n * ε ^ 2 := by simp
      _ < 1 ^ 2 := by
        rw [hε]
        have hn1 : (0 : ℝ) < n + 1 := by positivity
        rw [div_pow, ← mul_div_assoc, div_lt_iff₀ (by positivity)]
        nlinarith [Nat.cast_nonneg (α := ℝ) n]
  have := heq hxb
  simpa using this

/-- E5 input (TeX 1355–1359): a signed test reproducing values of polynomials of degree
`≤ N`. -/
theorem polynomial_test (N : ℕ) :
    ∃ η : E n → ℝ, ContDiff ℝ ∞ η ∧ tsupport η ⊆ Metric.ball 0 1 ∧
      ∀ P : MvPolynomial (Fin n) ℝ, P.totalDegree ≤ N →
        ∫ x, η x * MvPolynomial.eval (fun i => x i) P = MvPolynomial.eval 0 P := by
  let ev0 : Module.Dual ℝ (MvPolynomial.restrictTotalDegree (Fin n) ℝ N) :=
    { toFun := fun P => MvPolynomial.eval 0 P.1
      map_add' := fun P Q => by simp
      map_smul' := fun c P => by simp }
  have hmem : ev0 ∈ LinearMap.range (bumpPairing n N) := by
    rw [← Subspace.dualCoannihilator_dualAnnihilator_eq (W := LinearMap.range (bumpPairing n N))]
    rw [Submodule.mem_dualAnnihilator]
    intro P hP
    rw [Submodule.mem_dualCoannihilator] at hP
    have hP0 : P.1 = 0 := polynomial_zero_of_pairing_zero N P.1 (fun η hη =>
      hP (bumpPairing n N ⟨η, hη⟩) ⟨⟨η, hη⟩, rfl⟩)
    show MvPolynomial.eval 0 P.1 = 0
    rw [hP0]; simp
  obtain ⟨η, hη⟩ := hmem
  refine ⟨η.1, η.2.1, η.2.2, fun P hP => ?_⟩
  have := congrArg (fun φ => φ ⟨P, (MvPolynomial.mem_restrictTotalDegree _ _ _).mpr hP⟩) hη
  exact this

end LocalCalderon.Thm21
