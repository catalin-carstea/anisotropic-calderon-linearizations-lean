module

public import Proof.LocalCalderon.CollarF1IntegrationDomain
public import Proof.LocalCalderon.CollarF1ProductMetric
public import Proof.LocalCalderon.CollarCurvCalc
import Proof.LocalCalderon.CollarD1Radius
import Proof.LocalCalderon.CollarCurv
import Proof.LocalCalderon.CollarD4Comp
import Mathlib

public section
noncomputable section
namespace LocalCalderon.Thm21.Geom.Energy

open LocalCalderon.Thm21 Set Filter
open scoped ContDiff Matrix Topology
variable {n : ℕ}

@[expose] def collarLogScale (C : Collar n) (m : ℕ) (s : ℝ) (x : E n) : ℝ :=
  C.ε * x C.vert + C.vr m s x

theorem h_eq_conformal (C : Collar n) (m : ℕ) {s : ℝ} (hs : 0 < s) (j : Fin 2) :
    C.h m s j = D1.ccConf (C.gm j) (collarLogScale C m s) := by
  funext x
  simp only [Collar.h, Collar.gam, D1.ccConf, collarLogScale, smul_smul]
  have hExp : Real.exp (-2 * C.vr m s x) = (C.r m s x ^ 2)⁻¹ := by
    rw [show -2 * C.vr m s x = -(C.vr m s x + C.vr m s x) by ring,
      Real.exp_neg, Real.exp_add, Collar.vr, Real.exp_log (D1.cc_r_pos C m hs x), pow_two]
  rw [show -2 * (C.ε * x C.vert + C.vr m s x) = -2 * (C.ε * x C.vert) +
      -2 * C.vr m s x by ring, Real.exp_add, hExp, mul_comm]

theorem contDiffAt_collarLogScale (C : Collar n) (m : ℕ) {s : ℝ} (hs : 0 < s) {x : E n}
    (hx : x ∈ C.Ωc) : ContDiffAt ℝ ∞ (collarLogScale C m s) x := by
  let pr : E n →L[ℝ] ℝ := EuclideanSpace.proj C.vert
  have hpr : ContDiff ℝ ∞ (fun z : E n => z C.vert) := pr.contDiff
  have hφ : ContDiff ℝ ∞ (fun z : E n => C.ε * z C.vert) := contDiff_const.mul hpr
  have hϱ : ContDiffAt ℝ ∞ (C.vr m s) x := by
    rw [D1.vr_eq C m hs]
    exact (D1.contDiff_fprof m hs C.t₀).contDiffAt.comp x (D1.contDiffAt_ψ C hx)
  exact hφ.contDiffAt.add hϱ

theorem collar_h_smoothElliptic (C : Collar n) (m : ℕ) {s : ℝ} (hs : 0 < s) (j : Fin 2) :
    SmoothElliptic (C.Ωc : Set (E n)) (C.h m s j) := by
  rw [h_eq_conformal C m hs j]
  refine ⟨fun i k x hx => ?_, fun x hx => ?_⟩
  · have hϱ := contDiffAt_collarLogScale C m hs hx
    exact (((contDiffAt_const.mul hϱ).exp).mul
      ((C.gm_smooth j i k).contDiffAt (C.Ω.isOpen.mem_nhds (C.Ωc_sub hx)))).contDiffWithinAt
  · exact (C.gm_posDef j x (C.Ωc_sub hx)).smul (Real.exp_pos _)

theorem collar_h_symm_germ (C : Collar n) (m : ℕ) {s : ℝ} (hs : 0 < s) (j : Fin 2)
    {x : E n} (hx : x ∈ C.Ωc) :
    ∀ᶠ y in 𝓝 x, (C.h m s j y).transpose = C.h m s j y :=
  Filter.mem_of_superset (C.Ωc.isOpen.mem_nhds hx) fun y hy =>
    (Matrix.isHermitian_iff_isSymm.1 ((collar_h_smoothElliptic C m hs j).2 y hy).isHermitian).eq

theorem contDiffAt_collar_radius_beta (C : Collar n) (m : ℕ) {s : ℝ} (hs : 0 < s)
    {x : E n} (hx : x ∈ C.Ωc) :
    ContDiffAt ℝ ∞ (C.r m s) x ∧ ContDiffAt ℝ ∞ (C.β m s) x := by
  have ht : ContDiffAt ℝ ∞ C.t x := (D1.contDiffAt_ψ C hx).sub contDiffAt_const
  have hw : ContDiffAt ℝ ∞ (fun z => wS s (C.t z)) x :=
    (D1.contDiff_wS hs).contDiffAt.comp x ht
  constructor
  · rw [show C.r m s = fun y => wS s (C.t y) ^ m from funext (BG.Collar_r_eq C hs)]
    exact hw.pow m
  · have he : ContDiffAt ℝ ∞ (fun z => Real.exp (C.t z / s)) x := (ht.div_const s).exp
    exact (contDiffAt_const.mul (he.div (contDiffAt_const.add he)
      (show 1 + Real.exp (C.t x / s) ≠ 0 from by positivity))).div hw
      (RadiusAux.wS_pos s _ hs).ne'

end LocalCalderon.Thm21.Geom.Energy
