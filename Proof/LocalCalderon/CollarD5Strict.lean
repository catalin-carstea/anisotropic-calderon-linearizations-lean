module

public import Proof.LocalCalderon.CollarD5HessCoords
public import Proof.LocalCalderon.CollarD5Conformal
import Proof.LocalCalderon.PropGermStrict
import Mathlib

/-! Stability of the strict mixed test under an error in the second connection. -/

@[expose] public section
noncomputable section
namespace LocalCalderon.Thm21.Geom
open LocalCalderon.Thm21 PG
open scoped ContDiff
variable {n : ℕ}

/-- Difference of the two quadratic forms when the second connection is changed. -/
theorem QF_second_connection (h k : MetricField n) (ρ : P n → ℝ) (p : P n) (u v : Fin n → ℝ) :
    QF h h ρ p u v - QF h k ρ p u v =
      ∑ i, ∑ j, (∑ l, (christoffel k p.2 l i j - christoffel h p.2 l i j) * ry ρ p l) * v i * v j := by
  simp only [QF, hyy, sub_mul, Finset.sum_sub_distrib]
  ring

/-- A one-sided tangential gap for the reference Hessian suffices, with a
connection error bound for the two second-factor directions. -/
theorem mixedTest_of_connection_error
    {h k : MetricField n} {ρ : P n → ℝ} {p : P n} (hf : ContDiffAt ℝ 2 ρ p)
    (hrx : ∃ i, rx ρ p i ≠ 0) (hry : ∃ i, ry ρ p i ≠ 0)
    (he : gInner h p.1 (grF h p.1 (rx ρ p)) (grF h p.1 (rx ρ p)) = 1)
    {gap err : ℝ} (herr : 2 * err < gap)
    (hpos : ∀ U V, 0 ≤ prodHess h h ρ p U V)
    (hgap : ∀ U V,
      gIn h p.1 U (WithLp.toLp 2 (grF h p.1 (rx ρ p))) = 0 →
      gap * gIn h p.1 U U ≤ prodHess h h ρ p U V)
    (hdiff : ∀ u v,
      gInner k p.2 v v = gInner k p.2 (aF k p.2 (ry ρ p)) (aF k p.2 (ry ρ p)) →
      QF h h ρ p u v - QF h k ρ p u v ≤ err) :
    MixedTest h k ρ p := by
  refine mixedTest_iff.mpr ⟨hrx, hry, ?_⟩
  intro v w hvt _ hvn hwn
  have ha : aF h p.1 (rx ρ p) = grF h p.1 (rx ρ p) := by rw [aF, he, inv_one, one_smul]
  have ht : gIn h p.1 (WithLp.toLp 2 v) (WithLp.toLp 2 (grF h p.1 (rx ρ p))) = 0 := by
    rw [ha] at hvt
    exact hvt
  have hv : gIn h p.1 (WithLp.toLp 2 v) (WithLp.toLp 2 v) = 1 := by
    change gInner h p.1 v v = 1
    rw [hvn, ha, he]
  let a := aF h p.1 (rx ρ p)
  let b := aF k p.2 (ry ρ p)
  have hneg : gInner k p.2 (-b) (-b) = gInner k p.2 b b := by
    rw [show -b = (-1 : ℝ) • b by simp, PG.gInner_smul_left, PG.gInner_smul_right]
    ring
  have hn := hpos (WithLp.toLp 2 a) (WithLp.toLp 2 (-b))
  have hg := hgap (WithLp.toLp 2 v) (WithLp.toLp 2 w) ht
  rw [prodHess_eq_QF hf] at hn hg
  rw [hv, mul_one] at hg
  change 0 < QF h k ρ p a (-b) + QF h k ρ p v w
  linarith [hdiff a (-b) hneg, hdiff v w hwn]

end LocalCalderon.Thm21.Geom
