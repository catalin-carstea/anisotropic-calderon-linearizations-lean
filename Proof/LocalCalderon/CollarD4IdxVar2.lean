module

public import Proof.LocalCalderon.CollarD4IdxVar
import Mathlib

/-! # D4 index bound, step 3: first and second variation of the energy -/

@[expose] public section
noncomputable section
namespace LocalCalderon.Thm21.Geom.Idx
open Set Filter Topology LocalCalderon.Thm21 LocalCalderon.Thm21.Geom.D1
open scoped ContDiff
variable {n : ℕ}

theorem hasDerivAt_slice_t {φ : ℝ × ℝ → ℝ} {e t : ℝ} (h : DifferentiableAt ℝ φ (e, t)) :
    HasDerivAt (fun t' => φ (e, t')) (fderiv ℝ φ (e, t) (0, 1)) t := by
  have h1 : HasDerivAt (fun t' : ℝ => ((e, t') : ℝ × ℝ)) ((0 : ℝ), (1 : ℝ)) t :=
    (hasDerivAt_const t e).prodMk (hasDerivAt_id t)
  exact h.hasFDerivAt.comp_hasDerivAt t h1

theorem hasDerivAt_slice_e {φ : ℝ × ℝ → ℝ} {e t : ℝ} (h : DifferentiableAt ℝ φ (e, t)) :
    HasDerivAt (fun e' => φ (e', t)) (fderiv ℝ φ (e, t) (1, 0)) e := by
  have h1 : HasDerivAt (fun e' : ℝ => ((e', t) : ℝ × ℝ)) ((1 : ℝ), (0 : ℝ)) e :=
    (hasDerivAt_id e).prodMk (hasDerivAt_const e t)
  exact h.hasFDerivAt.comp_hasDerivAt e h1

namespace GeoFam
variable {G : MetricField n} {F : ℝ × ℝ → E n} {N : Set (ℝ × ℝ)} (H : GeoFam G F N)
  {ε : ℝ} (hbox : ∀ e ∈ Ioo (-ε) ε, ∀ t ∈ Icc (0 : ℝ) 1, (e, t) ∈ N)
include H

theorem Sf_diff {q : ℝ × ℝ} (hq : q ∈ N) : DifferentiableAt ℝ (Sf G F) q :=
  differentiableAt_gIn_comp G (H.hGdiff hq) (hdiffAt H.smooth q)
    (hdiffAt (contDiff_pt H.smooth) q) (hdiffAt (contDiff_pt H.smooth) q)

theorem Pf_diff {q : ℝ × ℝ} (hq : q ∈ N) : DifferentiableAt ℝ (Pf G F) q :=
  differentiableAt_gIn_comp G (H.hGdiff hq) (hdiffAt H.smooth q)
    (hdiffAt (contDiff_pe H.smooth) q) (hdiffAt (contDiff_pt H.smooth) q)

include hbox in
/-- `⟨X,X⟩` is constant along each geodesic. -/
theorem Sf_const {e : ℝ} (he : e ∈ Ioo (-ε) ε) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    Sf G F (e, t) = Sf G F (e, 0) := by
  have hd : ∀ t' ∈ Icc (0 : ℝ) 1, HasDerivAt (fun t'' => Sf G F (e, t'')) 0 t' := by
    intro t' ht'
    have := hasDerivAt_slice_t (H.Sf_diff (hbox e he t' ht'))
    rwa [H.Sf_t (hbox e he t' ht')] at this
  have hcont : ContinuousOn (fun t'' => Sf G F (e, t'')) (Icc 0 1) :=
    fun t' ht' => (hd t' ht').continuousAt.continuousWithinAt
  have := constant_of_has_deriv_right_zero hcont
    (fun t' ht' => (hd t' ⟨ht'.1, ht'.2.le⟩).hasDerivWithinAt) t ht
  simpa using this

include hbox in
theorem Sf_e_const {e : ℝ} (he : e ∈ Ioo (-ε) ε) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    fderiv ℝ (Sf G F) (e, t) (1, 0) = fderiv ℝ (Sf G F) (e, 0) (1, 0) := by
  have h1 := hasDerivAt_slice_e (H.Sf_diff (hbox e he t ht))
  have h0 := hasDerivAt_slice_e (H.Sf_diff (hbox e he 0 ⟨le_rfl, zero_le_one⟩))
  have hev : (fun e' => Sf G F (e', t)) =ᶠ[𝓝 e] fun e' => Sf G F (e', 0) := by
    filter_upwards [Ioo_mem_nhds he.1 he.2] with e' he'
    exact H.Sf_const hbox he' ht
  exact (h1.congr_of_eventuallyEq hev.symm |>.unique h0).symm ▸ rfl


include hbox in
theorem Pf_diff_eq {e : ℝ} (he : e ∈ Ioo (-ε) ε) :
    Pf G F (e, 1) - Pf G F (e, 0) = (1 / 2) * fderiv ℝ (Sf G F) (e, 0) (1, 0) := by
  have hd : ∀ t ∈ uIcc (0 : ℝ) 1, HasDerivAt (fun t' => Pf G F (e, t'))
      ((1 / 2) * fderiv ℝ (Sf G F) (e, 0) (1, 0)) t := by
    intro t ht
    rw [uIcc_of_le zero_le_one] at ht
    have := hasDerivAt_slice_t (H.Pf_diff (hbox e he t ht))
    rwa [H.Pf_t_eq (hbox e he t ht), H.Sf_e_const hbox he ht] at this
  have := intervalIntegral.integral_eq_sub_of_hasDerivAt hd intervalIntegrable_const
  simp at this
  linarith

include hbox in
theorem hasDerivAt_energy {e : ℝ} (he : e ∈ Ioo (-ε) ε) :
    HasDerivAt (fun e' => Sf G F (e', 0) / 2) (Pf G F (e, 1) - Pf G F (e, 0)) e := by
  have h0 := hasDerivAt_slice_e (H.Sf_diff (hbox e he 0 ⟨le_rfl, zero_le_one⟩))
  rw [H.Pf_diff_eq hbox he]
  have := h0.div_const 2
  convert this using 1
  ring


/-- `⟨Y, D_t Y⟩`. -/
def Qf (G : MetricField n) (F : ℝ × ℝ → E n) : ℝ × ℝ → ℝ :=
  fun q => gIn G (F q) (pe F q) (covd G F (0, 1) (pe F) q)

theorem covd_diff {q : ℝ × ℝ} (hq : q ∈ N) {V : ℝ × ℝ → E n} (hV : ContDiff ℝ ∞ V)
    (w : ℝ × ℝ) : DifferentiableAt ℝ (covd G F w V) q := by
  have hs : ∀ U : ℝ × ℝ → E n, ContDiff ℝ ∞ U →
      DifferentiableAt ℝ (fun q' => fderiv ℝ U q' w) q := fun U hU =>
    hdiffAt ((hU.fderiv_right (by simp)).clm_apply contDiff_const) q
  exact (hs V hV).add (differentiableAt_chr_comp G (H.hΓ hq) (hdiffAt H.smooth q) (hs F H.smooth)
    (hdiffAt hV q))

/-- `∂_e ⟨Y, X⟩` at a point where `D_e Y = 0`. -/
theorem Pf_e {q : ℝ × ℝ} (hq : q ∈ N) (h : covd G F (1, 0) (pe F) q = 0) :
    fderiv ℝ (Pf G F) q (1, 0) = Qf G F q := by
  have hX : DifferentiableAt ℝ (pt F) q := hdiffAt (contDiff_pt H.smooth) q
  have hY : DifferentiableAt ℝ (pe F) q := hdiffAt (contDiff_pe H.smooth) q
  show fderiv ℝ (fun q' => gIn G (F q') (pe F q') (pt F q')) q (1, 0) = _
  rw [H.gIn_covd hq hY hX, h, ← H.covd_sym hq]
  simp [gIn, gInner, Qf]

theorem hasDerivAt_Psi (h1 : covd G F (1, 0) (pe F) (0, 1) = 0)
    (h0 : covd G F (1, 0) (pe F) (0, 0) = 0) (hq1 : ((0 : ℝ), (1 : ℝ)) ∈ N)
    (hq0 : ((0 : ℝ), (0 : ℝ)) ∈ N) :
    HasDerivAt (fun e => Pf G F (e, 1) - Pf G F (e, 0)) (Qf G F (0, 1) - Qf G F (0, 0)) 0 := by
  have a1 := hasDerivAt_slice_e (H.Pf_diff hq1)
  have a0 := hasDerivAt_slice_e (H.Pf_diff hq0)
  rw [H.Pf_e hq1 h1] at a1
  rw [H.Pf_e hq0 h0] at a0
  exact a1.sub a0


theorem Qf_diff {q : ℝ × ℝ} (hq : q ∈ N) : DifferentiableAt ℝ (Qf G F) q :=
  differentiableAt_gIn_comp G (H.hGdiff hq) (hdiffAt H.smooth q)
    (hdiffAt (contDiff_pe H.smooth) q) (H.covd_diff hq (contDiff_pe H.smooth) _)

theorem Qf_t {q : ℝ × ℝ} (hq : q ∈ N) :
    fderiv ℝ (Qf G F) q (0, 1) =
      gIn G (F q) (covd G F (0, 1) (pe F) q) (covd G F (0, 1) (pe F) q) +
        gIn G (F q) (pe F q) (riem G (F q) (pt F q) (pe F q) (pt F q)) := by
  show fderiv ℝ (fun q' => gIn G (F q') (pe F q') (covd G F (0, 1) (pe F) q')) q (0, 1) = _
  rw [H.gIn_covd hq (hdiffAt (contDiff_pe H.smooth) q) (H.covd_diff hq (contDiff_pe H.smooth) _),
    H.jacobi hq]

/-- The second variation, in lower-bound form. -/
theorem second_variation {φ : ℝ → ℝ} (hφ : ContinuousOn φ (Icc 0 1))
    (hbd : ∀ t ∈ Ioo (0 : ℝ) 1,
      φ t ≤ gIn G (F (0, t)) (covd G F (0, 1) (pe F) (0, t)) (covd G F (0, 1) (pe F) (0, t)) +
        gIn G (F (0, t)) (pe F (0, t)) (riem G (F (0, t)) (pt F (0, t)) (pe F (0, t)) (pt F (0, t))))
    (hN : ∀ t ∈ Icc (0 : ℝ) 1, ((0 : ℝ), t) ∈ N) :
    (∫ t in (0 : ℝ)..1, φ t) ≤ Qf G F (0, 1) - Qf G F (0, 0) := by
  have hd : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt (fun t' => Qf G F (0, t'))
      (gIn G (F (0, t)) (covd G F (0, 1) (pe F) (0, t)) (covd G F (0, 1) (pe F) (0, t)) +
        gIn G (F (0, t)) (pe F (0, t)) (riem G (F (0, t)) (pt F (0, t)) (pe F (0, t)) (pt F (0, t)))) t := by
    intro t ht
    have := hasDerivAt_slice_t (H.Qf_diff (hN t ht))
    rwa [H.Qf_t (hN t ht)] at this
  have hcont : ContinuousOn (fun t' => Qf G F (0, t')) (Icc 0 1) :=
    fun t ht => (hd t ht).continuousAt.continuousWithinAt
  exact intervalIntegral.integral_le_sub_of_hasDeriv_right_of_le zero_le_one hcont
    (fun t ht => (hd t ⟨ht.1.le, ht.2.le⟩).hasDerivWithinAt) (hφ.integrableOn_Icc) hbd

end GeoFam

end LocalCalderon.Thm21.Geom.Idx
