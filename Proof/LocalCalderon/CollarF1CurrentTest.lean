module

public import Proof.LocalCalderon.CollarF1LevelVanishing
public import Proof.LocalCalderon.CollarF1CovDiv
import Mathlib

/-! Integrating the Riemannian Rellich current through an inner level. -/

@[expose] public section
noncomputable section
namespace LocalCalderon.Thm21.Geom.Energy

open LocalCalderon.Thm21 Set MeasureTheory Filter
open scoped ContDiff Topology BigOperators Matrix
variable {n : ℕ}

theorem rellichCurrent_contDiff {A : E n → Matrix (Fin n) (Fin n) ℝ}
    {V : E n → Fin n → ℝ} {u : E n → ℝ}
    (hA : ∀ i j, ContDiff ℝ 1 (fun y => A y i j))
    (hV : ∀ i, ContDiff ℝ 1 (fun y => V y i)) (hu : ContDiff ℝ 2 u) (i : Fin n) :
    ContDiff ℝ 1 (fun y => rellichCurrent A V u y i) := by
  have hdu (j : Fin n) : ContDiff ℝ 1 (d1 u j) :=
    (hu.fderiv_right (m := 1) le_rfl).clm_apply contDiff_const
  unfold rellichCurrent fluxEnergy coordDot energyFlux
  fun_prop

theorem rellichCurrent_zero_off {A : E n → Matrix (Fin n) (Fin n) ℝ}
    {V : E n → Fin n → ℝ} {u : E n → ℝ} {x : E n}
    (hx : x ∉ tsupport u) (i : Fin n) : rellichCurrent A V u x i = 0 := by
  have hdu (j : Fin n) : d1 u j x = 0 :=
    image_eq_zero_of_notMem_tsupport (f := d1 u j)
      (fun h => hx (tsupport_fderiv_apply_subset (f := u) ℝ (axis j) h))
  simp [rellichCurrent, fluxEnergy, coordDot, energyFlux, hdu]

theorem rellichCurrent_compact {A : E n → Matrix (Fin n) (Fin n) ℝ}
    {V : E n → Fin n → ℝ} {u : E n → ℝ} (hu : HasCompactSupport u) (i : Fin n) :
    HasCompactSupport (fun y => rellichCurrent A V u y i) := by
  apply hu.of_isClosed_subset (isClosed_tsupport _)
  apply closure_minimal _ (isClosed_tsupport _)
  intro x hx
  by_contra he
  exact hx (rellichCurrent_zero_off he i)

theorem coordDiv_Riemannian_current {g : MetricField n} {A : E n → Matrix (Fin n) (Fin n) ℝ}
    {V : E n → Fin n → ℝ} {u : E n → ℝ} {x : E n}
    (hg : ∀ i j, DifferentiableAt ℝ (fun y => g y i j) x) (hdet : 0 < (g x).det)
    (hsym : ∀ᶠ y in nhds x, (g y).transpose = g y)
    (hA : ∀ i j, ContDiff ℝ 1 (fun y => A y i j))
    (hV : ∀ i, ContDiff ℝ 1 (fun y => V y i)) (hu : ContDiff ℝ 2 u) :
    coordDiv (fun y i => Jg g y * rellichCurrent A V u y i) x =
      Jg g x * covDiv g (rellichCurrent A V u) x :=
  coordDiv_Jg_mul hg hdet hsym (fun i =>
    (rellichCurrent_contDiff hA hV hu i).differentiable one_ne_zero x)

theorem integral_covRellich_above_le_zero {g : MetricField n}
    {A : E n → Matrix (Fin n) (Fin n) ℝ} {V : E n → Fin n → ℝ} {u l : E n → ℝ}
    (hg : ∀ x i j, DifferentiableAt ℝ (fun y => g y i j) x)
    (hdet : ∀ x, 0 < (g x).det) (hsym : ∀ x, (g x).transpose = g x)
    (hJ : ContDiff ℝ 1 (Jg g)) (hA : ∀ i j, ContDiff ℝ 1 (fun y => A y i j))
    (hV : ∀ i, ContDiff ℝ 1 (fun y => V y i)) (hu : ContDiff ℝ 2 u) (huc : HasCompactSupport u)
    (hl : ContDiff ℝ 1 l) (hflux : ∀ x, 0 ≤ coordDot (fun i => d1 l i x) (rellichCurrent A V u x)) :
    (∫ x in {x | 1 < l x}, Jg g x * covDiv g (rellichCurrent A V u) x) ≤ 0 := by
  have hcur (i : Fin n) : ContDiff ℝ 1 (fun y => Jg g y * rellichCurrent A V u y i) :=
    hJ.mul (rellichCurrent_contDiff hA hV hu i)
  have hK (i : Fin n) : HasCompactSupport (fun y => Jg g y * rellichCurrent A V u y i) :=
    (rellichCurrent_compact huc i).mul_left
  have hsign (x : E n) :
      0 ≤ coordDot (fun i => d1 l i x) (fun i => Jg g x * rellichCurrent A V u x i) := by
    have he :
        coordDot (fun i => d1 l i x) (fun i => Jg g x * rellichCurrent A V u x i) =
          Jg g x * coordDot (fun i => d1 l i x) (rellichCurrent A V u x) := by
      simp only [coordDot, mul_left_comm (d1 _ _ _), Finset.mul_sum]
    rw [he]
    exact mul_nonneg (Real.sqrt_nonneg _) (hflux x)
  have h := integral_coordDiv_above_le_zero hl hcur hK hsign
  simp_rw [coordDiv_Riemannian_current (hg _) (hdet _) (Eventually.of_forall hsym) hA hV hu] at h
  exact h

theorem integral_covRellich_above_eq_zero {g : MetricField n}
    {A : E n → Matrix (Fin n) (Fin n) ℝ} {V : E n → Fin n → ℝ} {u l : E n → ℝ} {D : ℝ}
    (hg : ∀ x i j, DifferentiableAt ℝ (fun y => g y i j) x)
    (hdet : ∀ x, 0 < (g x).det) (hsym : ∀ x, (g x).transpose = g x)
    (hJ : ContDiff ℝ 1 (Jg g)) (hA : ∀ i j, ContDiff ℝ 1 (fun y => A y i j))
    (hV : ∀ i, ContDiff ℝ 1 (fun y => V y i)) (hu : ContDiff ℝ 2 u) (huc : HasCompactSupport u)
    (hl : ContDiff ℝ 1 l) (hD : 0 ≤ D)
    (hflux : ∀ x, |coordDot (fun i => d1 l i x)
      (fun i => Jg g x * rellichCurrent A V u x i)| ≤ D * |l x - 1|) :
    (∫ x in {x | 1 < l x}, Jg g x * covDiv g (rellichCurrent A V u) x) = 0 := by
  have hcur (i : Fin n) : ContDiff ℝ 1 (fun y => Jg g y * rellichCurrent A V u y i) :=
    hJ.mul (rellichCurrent_contDiff hA hV hu i)
  have hK (i : Fin n) : HasCompactSupport (fun y => Jg g y * rellichCurrent A V u y i) :=
    (rellichCurrent_compact huc i).mul_left
  have h := integral_coordDiv_above_eq_zero hl hcur hK hD hflux
  simp_rw [coordDiv_Riemannian_current (hg _) (hdet _) (Eventually.of_forall hsym) hA hV hu] at h
  exact h

end LocalCalderon.Thm21.Geom.Energy
