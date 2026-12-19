module

public import Proof.LocalCalderon.CollarD4IdxLower
public import Proof.LocalCalderon.CollarD1Radius
public import Proof.LocalCalderon.CollarCurv
public import Proof.LocalCalderon.PropGermStrict
import Mathlib

/-! # D4 index bound: regularity of the collar metric `h` along curves in `Ωc` -/

@[expose] public section
noncomputable section
namespace LocalCalderon.Thm21.Geom.Idx
open Set Filter Topology LocalCalderon.Thm21 LocalCalderon.Thm21.Geom.D1
open scoped ContDiff
variable {n : ℕ}

theorem h_entry (C : Collar n) (m : ℕ) {s : ℝ} (hs : 0 < s) (j : Fin 2) (x : E n) (a b : Fin n) :
    C.h m s j x a b = (C.r m s x ^ 2)⁻¹ * (Real.exp (-2 * (C.ε * x C.vert)) * C.gm j x a b) := by
  simp [Collar.h, Collar.gam, Matrix.smul_apply]

theorem contDiffAt_r (C : Collar n) (m : ℕ) {s : ℝ} (hs : 0 < s) {x : E n} (hx : x ∈ C.Ωc) :
    ContDiffAt ℝ ∞ (fun z => C.r m s z) x := by
  have hψ : ContDiffAt ℝ ∞ C.ψ x := (C.ψ_smooth x hx).contDiffAt (C.Ωc.isOpen.mem_nhds hx)
  have : (fun z => C.r m s z) = fun z => wS s (C.ψ z - C.t₀) ^ m := by
    funext z; simp [Collar.r, Collar.t, rS, hs.ne']
  rw [this]
  exact (((contDiff_wS hs).contDiffAt).comp x (hψ.sub contDiffAt_const)).pow m

theorem h_contDiffAt (C : Collar n) (m : ℕ) {s : ℝ} (hs : 0 < s) {x : E n} (hx : x ∈ C.Ωc)
    (a b : Fin n) : ContDiffAt ℝ 2 (fun z => C.h m s 0 z a b) x := by
  have hΩ : x ∈ C.Ω := C.Ωc_sub hx
  have hgm : ContDiffAt ℝ ∞ (fun z => C.gm 0 z a b) x :=
    (C.gm_smooth 0 a b x hΩ).contDiffAt (C.Ω.isOpen.mem_nhds hΩ)
  have hr := contDiffAt_r C m hs hx
  have hr0 : C.r m s x ^ 2 ≠ 0 := (pow_pos (cc_r_pos C m hs x) 2).ne'
  have hexp : ContDiffAt ℝ ∞ (fun z : E n => Real.exp (-2 * (C.ε * z C.vert))) x := by
    have : ContDiff ℝ ∞ (fun z : E n => z C.vert) :=
      (EuclideanSpace.proj C.vert : E n →L[ℝ] ℝ).contDiff
    exact (Real.contDiff_exp.comp (contDiff_const.mul (contDiff_const.mul this))).contDiffAt
  have key : ContDiffAt ℝ ∞ (fun z => C.h m s 0 z a b) x := by
    simp only [h_entry C m hs]
    exact ((hr.pow 2).inv hr0).mul (hexp.mul hgm)
  exact key.of_le (by simp)

theorem h_det (C : Collar n) (m : ℕ) {s : ℝ} (hs : 0 < s) {x : E n} (hx : x ∈ C.Ωc) :
    (C.h m s 0 x).det ≠ 0 := by
  have hΩ : x ∈ C.Ω := C.Ωc_sub hx
  have hd := (C.gm_posDef 0 x hΩ).det_pos
  have hc : (C.r m s x ^ 2)⁻¹ * Real.exp (-2 * (C.ε * x C.vert)) ≠ 0 :=
    mul_ne_zero (inv_ne_zero (pow_pos (cc_r_pos C m hs x) 2).ne') (Real.exp_pos _).ne'
  have : C.h m s 0 x = ((C.r m s x ^ 2)⁻¹ * Real.exp (-2 * (C.ε * x C.vert))) • C.gm 0 x := by
    simp [Collar.h, Collar.gam, smul_smul]
  rw [this, Matrix.det_smul]
  exact mul_ne_zero (pow_ne_zero _ hc) hd.ne'

theorem h_symm (C : Collar n) (m : ℕ) {s : ℝ} (hs : 0 < s) {x : E n} (hx : x ∈ C.Ωc) :
    ∀ᶠ z in 𝓝 x, (C.h m s 0 z).transpose = C.h m s 0 z := by
  filter_upwards [C.Ω.isOpen.mem_nhds (C.Ωc_sub hx)] with z hz
  have h1 := (C.gm_posDef 0 z hz).isHermitian
  have h2 : (C.gm 0 z).transpose = C.gm 0 z := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using h1.eq
  simp [Collar.h, Collar.gam, Matrix.transpose_smul, h2]

theorem h_nonneg (C : Collar n) (m : ℕ) {s : ℝ} (hs : 0 < s) {x : E n} (hx : x ∈ C.Ωc) (v : E n) :
    0 ≤ gIn (C.h m s 0) x v v := by
  have hΩ : x ∈ C.Ω := C.Ωc_sub hx
  have : C.h m s 0 = fun z => ((C.r m s z ^ 2)⁻¹ * Real.exp (-2 * (C.ε * z C.vert))) • C.gm 0 z := by
    funext z; simp [Collar.h, Collar.gam, smul_smul]
  rw [this, cc_gIn_smul_metric]
  refine mul_nonneg (mul_nonneg (inv_nonneg.2 (sq_nonneg _)) (Real.exp_pos _).le) ?_
  by_cases hv : (fun i => v i) = 0
  · simp only [gIn, hv]
    exact le_of_eq (PG.gInner_zero_left (C.gm 0) x 0).symm
  · exact (PG.gInner_pos (C.gm_posDef 0 x hΩ) hv).le

/-- `CurveOK` for the collar metric `h` along a geodesic (or any `C²` curve) in `Ωc`. -/
theorem h_curveOK (C : Collar n) (m : ℕ) {s : ℝ} (hs : 0 < s) {c : ℝ → E n}
    (hc2 : ∀ t ∈ Icc (0 : ℝ) 1, ContDiffAt ℝ 2 c t) (hcΩ : ∀ t ∈ Icc (0 : ℝ) 1, c t ∈ C.Ωc) :
    CurveOK (C.h m s 0) c := by
  have hd : ∀ t ∈ Icc (0 : ℝ) 1, DifferentiableAt ℝ c t := fun t ht =>
    (hc2 t ht).differentiableAt (by norm_num)
  refine ⟨hd, fun t ht => ⟨h_contDiffAt C m hs (hcΩ t ht), h_det C m hs (hcΩ t ht),
    h_symm C m hs (hcΩ t ht)⟩, fun t ht v => h_nonneg C m hs (hcΩ t ht) v, fun W => ?_⟩
  intro t ht
  have hc1 : ContinuousAt c t := (hd t ht).continuousAt
  have hA : DifferentiableAt ℝ (deriv c) t := by
    have h1 : ContDiffAt ℝ 1 (fderiv ℝ c) t := (hc2 t ht).fderiv_right (by norm_num)
    exact (h1.differentiableAt one_ne_zero).clm_apply (differentiableAt_const _)
  have hΓ : ∀ k i j, DifferentiableAt ℝ (fun w => christoffel (C.h m s 0) w k i j) (c t) :=
    fun k i j => cc_christoffel_differentiableAt _ _ (h_contDiffAt C m hs (hcΩ t ht))
      (h_det C m hs (hcΩ t ht)) k i j
  have : ContinuousAt (fun q => chr (C.h m s 0) (c q) (deriv c q) W) t :=
    (differentiableAt_chr_comp (C.h m s 0) (X := ℝ) (F := c) (A := deriv c) (B := fun _ => W)
      hΓ (hd t ht) hA (differentiableAt_const _)).continuousAt
  exact this.continuousWithinAt

end LocalCalderon.Thm21.Geom.Idx
