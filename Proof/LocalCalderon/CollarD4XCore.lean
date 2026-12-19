module

public import Proof.LocalCalderon.CollarD1Elem
public import Proof.LocalCalderon.CollarD4Affine
import Proof.LocalCalderon.CollarD4Jets
import Mathlib

-- Adapted from Proof/LocalCalderon/CollarD4Jets.lean (anisotropic-calderon-linearizations)

/-! # G4 helper: uniform bounded geometry of `ξ ↦ g(y + l ξ)` for a `Core` -/

@[expose] public section
noncomputable section
namespace LocalCalderon.Thm21.Geom.D4X
open LocalCalderon.Thm21 Set Metric Filter Construct
open scoped ContDiff ENNReal Topology
variable {n : ℕ}

/-- The metric of a `Core` seen in the ball of radius `l` around `y`. -/
def coreK (c : Core n) (y : E n) (l : ℝ) : MetricField n := fun ξ => c.g (y + l • ξ)

theorem core_mem {c : Core n} {y : E n} {l : ℝ} (hl : 0 < l)
    (hsub : Metric.ball y l ⊆ (c.Ω : Set (E n))) {ξ : E n} (hξ : ξ ∈ Metric.ball (0 : E n) 1) :
    y + l • ξ ∈ (c.Ω : Set (E n)) := by
  apply hsub
  rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hl.le]
  have := mem_ball_zero_iff.mp hξ
  nlinarith

theorem core_entry (c : Core n) (z : E n) (a b : Fin n) :
    c.g z a b = Real.exp (-2 * (c.ε * z c.vert)) * c.gm 0 z a b := rfl

theorem core_bounds (K : ℕ → ℝ) (hK0 : 0 < K 0) :
    ∃ Λ > (0 : ℝ), ∃ B : ℕ → ℝ, ∀ c : Core n, c.Bd K → ∀ y : E n, ∀ l : ℝ, 0 < l → l ≤ 1 →
      Metric.ball y l ⊆ (c.Ω : Set (E n)) →
      (∀ z ∈ (c.Ω : Set (E n)), ∀ v : E n, Λ⁻¹ * ‖v‖ ^ 2 ≤ gIn c.g z v v) ∧
      (∀ a b, ContDiffOn ℝ ∞ (fun ξ => coreK c y l ξ a b) (Metric.ball 0 1)) ∧
      (∀ ξ ∈ Metric.ball (0 : E n) 1, (coreK c y l ξ).IsSymm) ∧
      (∀ ξ ∈ Metric.ball (0 : E n) 1, ∀ v : E n,
        Λ⁻¹ * ‖v‖ ^ 2 ≤ gIn (coreK c y l) ξ v v ∧ gIn (coreK c y l) ξ v v ≤ Λ * ‖v‖ ^ 2) ∧
      (∀ j a b, ∀ ξ ∈ Metric.ball (0 : E n) 1,
        ‖iteratedFDeriv ℝ j (fun ξ => coreK c y l ξ a b) ξ‖ ≤ B j) := by
  set K0 := K 0
  set eM := Real.exp (2 * K0 ^ 2) with heM
  set Λ : ℝ := K0 * eM + eM * ((n : ℝ) ^ 2 * K0) + 1 with hΛ
  have heM0 : 0 < eM := Real.exp_pos _
  have hΛ0 : 0 < Λ := by positivity
  set D : ℝ := 2 * K0 + 1 with hD
  have hD1 : 1 ≤ D := by linarith
  refine ⟨Λ, hΛ0, fun j => ∑ q ∈ Finset.range (j + 1),
    (j.choose q : ℝ) * ((q.factorial : ℝ) * eM * D ^ q) * |K (j - q)|, ?_⟩
  intro c hc y l hl hl1 hsub
  have hΩ := hc.2.2.2.2.2.1
  have hεK : c.ε ≤ K0 := hc.2.2.2.2.2.2.1
  have hε0 := c.ε_pos
  have hmem := fun ξ (hξ : ξ ∈ Metric.ball (0 : E n) 1) => core_mem hl hsub hξ
  -- the phase `φ`
  set L : E n →L[ℝ] ℝ := (-2 * c.ε) • (EuclideanSpace.proj c.vert : E n →L[ℝ] ℝ) with hL
  have hLn : ‖L‖ ≤ 2 * K0 := by
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
    have hLv : L v = -2 * c.ε * v c.vert := by simp [hL]
    rw [Real.norm_eq_abs, hLv, abs_mul]
    have h1 : |v c.vert| ≤ ‖v‖ := by
      have := PiLp.norm_apply_le v c.vert; rwa [Real.norm_eq_abs] at this
    have h2 : |-2 * c.ε| ≤ 2 * K0 := by rw [abs_le]; constructor <;> nlinarith
    exact mul_le_mul h2 h1 (abs_nonneg _) (by positivity)
  have hLv : ∀ z ∈ (c.Ω : Set (E n)), |L z| ≤ 2 * K0 ^ 2 := by
    intro z hz
    have hz' : ‖z‖ ≤ K0 := (mem_ball_zero_iff.mp (hΩ hz)).le
    calc |L z| = ‖L z‖ := (Real.norm_eq_abs _).symm
      _ ≤ ‖L‖ * ‖z‖ := L.le_opNorm z
      _ ≤ 2 * K0 * K0 := mul_le_mul hLn hz' (norm_nonneg _) (by positivity)
      _ = 2 * K0 ^ 2 := by ring
  have hentry : ∀ a b, (fun ξ => coreK c y l ξ a b) =
      fun ξ => Real.exp (L (y + l • ξ)) * c.gm 0 (y + l • ξ) a b := by
    intro a b; funext ξ; simp only [coreK]; rw [core_entry]
    congr 2; simp [hL]; ring
  have haff : ContDiffOn ℝ ∞ (fun ξ : E n => y + l • ξ) (Metric.ball 0 1) :=
    contDiffOn_const.add (contDiffOn_id.const_smul l)
  have hPhi : ContDiffOn ℝ ∞ (fun ξ => L (y + l • ξ)) (Metric.ball (0 : E n) 1) :=
    L.contDiff.comp_contDiffOn haff
  have hE : ContDiffOn ℝ ∞ (fun ξ => Real.exp (L (y + l • ξ))) (Metric.ball (0 : E n) 1) :=
    Real.contDiff_exp.comp_contDiffOn hPhi
  have hG : ∀ a b, ContDiffOn ℝ ∞ (fun ξ => c.gm 0 (y + l • ξ) a b) (Metric.ball (0 : E n) 1) :=
    fun a b => (c.gm_smooth 0 a b).comp haff (fun ξ hξ => hmem ξ hξ)
  have hlowΩ : ∀ z ∈ (c.Ω : Set (E n)), ∀ v : E n, Λ⁻¹ * ‖v‖ ^ 2 ≤ gIn c.g z v v := by
    intro z hz v
    have hlo := Core.g_elliptic c hc hK0 _ hz v
    have e1 : Real.exp (-2 * K0 ^ 2) ≤ Real.exp (-2 * c.ε * K0) := by
      apply Real.exp_le_exp.mpr; nlinarith
    refine le_trans ?_ hlo
    have h1 : Λ⁻¹ ≤ K0⁻¹ * Real.exp (-2 * K0 ^ 2) := by
      have hx : Real.exp (-2 * K0 ^ 2) = eM⁻¹ := by
        rw [heM, ← Real.exp_neg]; ring_nf
      rw [hx, ← mul_inv]
      apply inv_anti₀ (by positivity)
      have : 0 ≤ eM * ((n : ℝ) ^ 2 * K0) := by positivity
      linarith
    have h2 : K0⁻¹ * Real.exp (-2 * K0 ^ 2) ≤ K0⁻¹ * Real.exp (-2 * c.ε * K0) :=
      mul_le_mul_of_nonneg_left e1 (by positivity)
    exact mul_le_mul_of_nonneg_right (h1.trans h2) (sq_nonneg _)
  refine ⟨hlowΩ, fun a b => by rw [hentry]; exact hE.mul (hG a b), ?_, ?_, ?_⟩
  · intro ξ hξ
    have hg : (c.gm 0 (y + l • ξ)).IsSymm := (c.gm_posDef 0 _ (hmem ξ hξ)).isHermitian
    simp only [coreK, Core.g]
    exact hg.smul _
  · intro ξ hξ v
    have hz := hmem ξ hξ
    have hlo := Core.g_elliptic c hc hK0 _ hz v
    have hup := gIn_le c hc hz v
    have hzv : |(y + l • ξ) c.vert| ≤ K0 := abs_apply_le_of_mem_ball (hΩ hz) c.vert
    have e1 : Real.exp (-2 * K0 ^ 2) ≤ Real.exp (-2 * c.ε * K0) := by
      apply Real.exp_le_exp.mpr; nlinarith
    have e2 : Real.exp (-2 * (c.ε * (y + l • ξ) c.vert)) ≤ eM := by
      apply Real.exp_le_exp.mpr
      have := (abs_le.mp hzv).1
      nlinarith
    have hgI : gIn (coreK c y l) ξ v v = gIn c.g (y + l • ξ) v v := rfl
    rw [hgI]
    constructor
    · exact hlowΩ _ hz v
    · rw [Core.gIn_g]
      have hgm0 : 0 ≤ gIn (c.gm 0) (y + l • ξ) v v := by
        have := hc.2.1 0 _ hz v
        have : 0 ≤ K0⁻¹ * ‖v‖ ^ 2 := by positivity
        linarith
      calc Real.exp (-2 * (c.ε * (y + l • ξ) c.vert)) * gIn (c.gm 0) (y + l • ξ) v v
          ≤ eM * (((n : ℝ) ^ 2 * K0) * ‖v‖ ^ 2) :=
            mul_le_mul e2 hup hgm0 heM0.le
        _ ≤ Λ * ‖v‖ ^ 2 := by
            have : 0 ≤ (K0 * eM + 1) * ‖v‖ ^ 2 := by positivity
            nlinarith
  · intro j a b ξ hξ
    rw [hentry, ← iteratedFDerivWithin_of_isOpen j isOpen_ball hξ]
    refine (norm_iteratedFDerivWithin_mul_le hE (hG a b) isOpen_ball.uniqueDiffOn hξ
      (by exact_mod_cast (le_top : (j : ℕ∞) ≤ ⊤))).trans ?_
    refine Finset.sum_le_sum fun q hq => ?_
    have hEb : ‖iteratedFDerivWithin ℝ q (fun ξ => Real.exp (L (y + l • ξ)))
        (Metric.ball (0 : E n) 1) ξ‖ ≤ (q.factorial : ℝ) * eM * D ^ q := by
      exact norm_iteratedFDerivWithin_comp_le (𝕜 := ℝ) (g := Real.exp)
        (f := fun ξ => L (y + l • ξ))
        (n := q) (s := Metric.ball (0 : E n) 1) (t := Set.univ) (x := ξ) (N := ∞)
        Real.contDiff_exp.contDiffOn hPhi (by exact_mod_cast (le_top : (q : ℕ∞) ≤ ⊤))
        uniqueDiffOn_univ isOpen_ball.uniqueDiffOn (fun _ _ => Set.mem_univ _) hξ
        (C := eM) (D := D)
        (fun i _ => by
          rw [iteratedFDerivWithin_univ, D4Local.norm_iteratedFDeriv_exp]
          apply Real.exp_le_exp.mpr
          exact (le_abs_self _).trans (hLv _ (hmem ξ hξ)))
        (fun i hi1 hiq => by
          rw [iteratedFDerivWithin_of_isOpen i isOpen_ball hξ]
          have h1 := D4Local.norm_iteratedFDeriv_affine_le' (f := fun z => L z) y hl.le i
            (ξ := ξ) (L.contDiff.contDiffAt.of_le (by exact_mod_cast le_top))
          refine h1.trans ?_
          by_cases hi : i = 1
          · subst hi
            rw [norm_iteratedFDeriv_one, L.fderiv, pow_one]
            calc l * ‖L‖ ≤ 1 * (2 * K0) := mul_le_mul hl1 hLn (norm_nonneg _) zero_le_one
              _ ≤ D ^ 1 := by rw [pow_one]; linarith
          · rw [D4Local.iteratedFDeriv_clm_eq_zero L (by omega), norm_zero, mul_zero]
            positivity)
    have hGb : ‖iteratedFDerivWithin ℝ (j - q) (fun ξ => c.gm 0 (y + l • ξ) a b)
        (Metric.ball (0 : E n) 1) ξ‖ ≤ |K (j - q)| := by
      rw [iteratedFDerivWithin_of_isOpen (j - q) isOpen_ball hξ]
      have h1 := D4Local.norm_iteratedFDeriv_affine_le c.Ω.isOpen (j - q)
        ((c.gm_smooth 0 a b).of_le (by exact WithTop.coe_le_coe.mpr le_top)) y hl.le (hmem ξ hξ)
      have h2 := hc.1 (j - q) 0 a b _ (hmem ξ hξ)
      refine h1.trans ?_
      calc l ^ (j - q) * ‖iteratedFDeriv ℝ (j - q) (fun z => c.gm 0 z a b) (y + l • ξ)‖
          ≤ 1 * K (j - q) := by
            apply mul_le_mul (pow_le_one₀ hl.le hl1) h2 (norm_nonneg _) zero_le_one
        _ ≤ |K (j - q)| := by rw [one_mul]; exact le_abs_self _
    calc (j.choose q : ℝ) * ‖iteratedFDerivWithin ℝ q (fun ξ => Real.exp (L (y + l • ξ)))
          (Metric.ball (0 : E n) 1) ξ‖ * ‖iteratedFDerivWithin ℝ (j - q)
            (fun ξ => c.gm 0 (y + l • ξ) a b) (Metric.ball (0 : E n) 1) ξ‖
        ≤ (j.choose q : ℝ) * ((q.factorial : ℝ) * eM * D ^ q) * |K (j - q)| := by
          gcongr

end LocalCalderon.Thm21.Geom.D4X
