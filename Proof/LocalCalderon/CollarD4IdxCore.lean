module

public import Proof.LocalCalderon.CollarD4IdxVar2
public import Proof.LocalCalderon.CollarD4IdxAlg
import Mathlib

/-! # D4 index bound, step 4: the second variation of length along a geodesic family -/

@[expose] public section
noncomputable section
namespace LocalCalderon.Thm21.Geom.Idx
open Set Filter Topology LocalCalderon.Thm21 LocalCalderon.Thm21.Geom.D1
open scoped ContDiff
open LocalCalderon.Thm21.Geom.Idx.GeoFam
variable {n : ℕ}

/-- The integrand `|D_tY^⊥|² + κ L² |Y^⊥|²` along the central geodesic. -/
def Phi (G : MetricField n) (F : ℝ × ℝ → E n) (κ : ℝ) (t : ℝ) : ℝ :=
  gIn G (F (0, t))
      (covd G F (0, 1) (pe F) (0, t) -
        (((1 / 2) * fderiv ℝ (Sf G F) (0, 0) (1, 0) / Sf G F (0, 0)) • pt F (0, t)))
      (covd G F (0, 1) (pe F) (0, t) -
        (((1 / 2) * fderiv ℝ (Sf G F) (0, 0) (1, 0) / Sf G F (0, 0)) • pt F (0, t))) +
    κ * Sf G F (0, 0) * gIn G (F (0, t))
      (pe F (0, t) - (Pf G F (0, t) / Sf G F (0, 0)) • pt F (0, t))
      (pe F (0, t) - (Pf G F (0, t) / Sf G F (0, 0)) • pt F (0, t))

namespace GeoFam
variable {G : MetricField n} {F : ℝ × ℝ → E n} {N : Set (ℝ × ℝ)} (H : GeoFam G F N)
  {ε : ℝ} (hε : 0 < ε) (hbox : ∀ e ∈ Ioo (-ε) ε, ∀ t ∈ Icc (0 : ℝ) 1, (e, t) ∈ N)
include H hε hbox

theorem A_const {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    gIn G (F (0, t)) (covd G F (0, 1) (pe F) (0, t)) (pt F (0, t)) =
      (1 / 2) * fderiv ℝ (Sf G F) (0, 0) (1, 0) := by
  have h0 : (0 : ℝ) ∈ Ioo (-ε) ε := ⟨by linarith, hε⟩
  have hq := hbox 0 h0 t ht
  rw [← H.Pf_t hq, H.Pf_t_eq hq, H.Sf_e_const hbox h0 ht]

theorem M_zero {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    gIn G (F (0, t)) (pt F (0, t)) (riem G (F (0, t)) (pt F (0, t)) (pe F (0, t)) (pt F (0, t))) = 0 := by
  have h0 : (0 : ℝ) ∈ Ioo (-ε) ε := ⟨by linarith, hε⟩
  have hq := hbox 0 h0 t ⟨ht.1.le, ht.2.le⟩
  let R : ℝ × ℝ → ℝ := fun q => gIn G (F q) (pt F q) (covd G F (0, 1) (pe F) q)
  have hR : DifferentiableAt ℝ R (0, t) :=
    differentiableAt_gIn_comp G (H.hGdiff hq) (hdiffAt H.smooth _)
      (hdiffAt (contDiff_pt H.smooth) _) (H.covd_diff hq (contDiff_pe H.smooth) _)
  have h1 := hasDerivAt_slice_t hR
  have hev : (fun t' => R (0, t')) =ᶠ[𝓝 t] fun _ => (1 / 2) * fderiv ℝ (Sf G F) (0, 0) (1, 0) := by
    filter_upwards [Icc_mem_nhds ht.1 ht.2] with t' ht'
    show gIn G (F (0, t')) (pt F (0, t')) (covd G F (0, 1) (pe F) (0, t')) = _
    rw [cc_gIn_symm G _ (H.metric _ (hbox 0 h0 t' ht')).2.2.self_of_nhds]
    exact H.A_const hε hbox ht'
  have h2 : HasDerivAt (fun t' => R (0, t')) 0 t := (hasDerivAt_const t _).congr_of_eventuallyEq hev
  have h3 := h1.unique h2
  have h4 : fderiv ℝ R (0, t) (0, 1) = gIn G (F (0, t)) (pt F (0, t))
      (riem G (F (0, t)) (pt F (0, t)) (pe F (0, t)) (pt F (0, t))) := by
    show fderiv ℝ (fun q => gIn G (F q) (pt F q) (covd G F (0, 1) (pe F) q)) (0, t) (0, 1) = _
    rw [H.gIn_covd hq (hdiffAt (contDiff_pt H.smooth) _) (H.covd_diff hq (contDiff_pe H.smooth) _),
      H.covd_t_pt hq, H.jacobi hq]
    simp [gIn, gInner]
  rw [← h4]; exact h3


theorem Phi_le {κ : ℝ} (hpos : 0 < Sf G F (0, 0))
    (hcurv : ∀ t ∈ Icc (0 : ℝ) 1, ∀ U : E n, gIn G (F (0, t)) U (pt F (0, t)) = 0 →
      gIn G (F (0, t)) (riem G (F (0, t)) U (pt F (0, t)) (pt F (0, t))) U ≤
        -(κ * Sf G F (0, 0)) * gIn G (F (0, t)) U U)
    {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    Phi G F κ t + ((1 / 2) * fderiv ℝ (Sf G F) (0, 0) (1, 0)) ^ 2 / Sf G F (0, 0) ≤
      gIn G (F (0, t)) (covd G F (0, 1) (pe F) (0, t)) (covd G F (0, 1) (pe F) (0, t)) +
        gIn G (F (0, t)) (pe F (0, t)) (riem G (F (0, t)) (pt F (0, t)) (pe F (0, t)) (pt F (0, t))) := by
  have h0 : (0 : ℝ) ∈ Ioo (-ε) ε := ⟨by linarith, hε⟩
  have ht' : t ∈ Icc (0 : ℝ) 1 := ⟨ht.1.le, ht.2.le⟩
  have hq := hbox 0 h0 t ht'
  have hsym := (H.metric _ hq).2.2.self_of_nhds
  set z := F (0, t) with hz
  set x := pt F (0, t) with hx
  set y := pe F (0, t) with hy
  set d := covd G F (0, 1) (pe F) (0, t) with hd
  set L2 := Sf G F (0, 0) with hL2
  set A := (1 / 2) * fderiv ℝ (Sf G F) (0, 0) (1, 0) with hA
  have hxx : gIn G z x x = L2 := H.Sf_const hbox h0 ht'
  have hdx : gIn G z d x = A := H.A_const hε hbox ht'
  have hM := H.M_zero hε hbox ht
  have hyx : Pf G F (0, t) = gIn G z y x := rfl
  have hcr := curv_reduce G z hsym x y (by rw [hxx]; exact hpos.ne') hM
  rw [hxx] at hcr
  have hxd : gIn G z x d = A := by rw [cc_gIn_symm G z hsym]; exact hdx
  have e1 : gIn G z (d - (A / L2) • x) (d - (A / L2) • x) = gIn G z d d - A ^ 2 / L2 := by
    rw [cc_gIn_sub_left, cc_gIn_sub_right, cc_gIn_sub_right, cc_gIn_smul_left, cc_gIn_smul_right,
      cc_gIn_smul_left, cc_gIn_smul_right, hdx, hxd, hxx]
    field_simp
    ring
  have hcv := hcurv t ht' (y - (gIn G z y x / L2) • x) hcr.1
  rw [cc_gIn_symm G z hsym (riem G z _ x x) _] at hcv
  unfold Phi
  rw [hyx, e1, hcr.2]
  nlinarith [hcv]


theorem Phi_cont (κ : ℝ) : ContinuousOn (Phi G F κ) (Icc 0 1) := by
  have h0 : (0 : ℝ) ∈ Ioo (-ε) ε := ⟨by linarith, hε⟩
  intro t ht
  have hq := hbox 0 h0 t ht
  set c1 : ℝ := (1 / 2) * fderiv ℝ (Sf G F) (0, 0) (1, 0) / Sf G F (0, 0) with hc1
  set L2 := Sf G F (0, 0) with hL2
  let V1 : ℝ × ℝ → E n := fun q => covd G F (0, 1) (pe F) q - c1 • pt F q
  let V2 : ℝ × ℝ → E n := fun q => pe F q - (Pf G F q / L2) • pt F q
  let Ψ : ℝ × ℝ → ℝ := fun q => gIn G (F q) (V1 q) (V1 q) + κ * L2 * gIn G (F q) (V2 q) (V2 q)
  have hX : DifferentiableAt ℝ (pt F) (0, t) := hdiffAt (contDiff_pt H.smooth) _
  have hV1 : DifferentiableAt ℝ V1 (0, t) :=
    (H.covd_diff hq (contDiff_pe H.smooth) _).sub (hX.const_smul c1)
  have hPf : DifferentiableAt ℝ (fun q => Pf G F q / L2) (0, t) := by
    simpa [div_eq_inv_mul] using (H.Pf_diff hq).const_mul L2⁻¹
  have hV2 : DifferentiableAt ℝ V2 (0, t) :=
    (hdiffAt (contDiff_pe H.smooth) _).sub (hPf.fun_smul hX)
  have hΨ : DifferentiableAt ℝ Ψ (0, t) :=
    (differentiableAt_gIn_comp G (H.hGdiff hq) (hdiffAt H.smooth _) hV1 hV1).add
      ((differentiableAt_gIn_comp G (H.hGdiff hq) (hdiffAt H.smooth _) hV2 hV2).const_mul _)
  have hc : Continuous fun t' : ℝ => ((0 : ℝ), t') := continuous_const.prodMk continuous_id
  have : ContinuousAt (fun t' => Ψ (0, t')) t := hΨ.continuousAt.comp (hc.continuousAt)
  exact this.continuousWithinAt


/-- **Second variation of length.**  `ℓ ℓ'' ≥ ∫ (|D_tY^⊥|² + κ ℓ² |Y^⊥|²)` for the length
`ℓ(e) = √⟨X,X⟩(e,0)` of the geodesics of the family, whose endpoints move along geodesics. -/
theorem ell_second {κ : ℝ} (hpos : 0 < Sf G F (0, 0))
    (h1 : covd G F (1, 0) (pe F) (0, 1) = 0) (h0' : covd G F (1, 0) (pe F) (0, 0) = 0)
    (hcurv : ∀ t ∈ Icc (0 : ℝ) 1, ∀ U : E n, gIn G (F (0, t)) U (pt F (0, t)) = 0 →
      gIn G (F (0, t)) (riem G (F (0, t)) U (pt F (0, t)) (pt F (0, t))) U ≤
        -(κ * Sf G F (0, 0)) * gIn G (F (0, t)) U U)
    (f : ℝ → ℝ) (hf : ∀ e ∈ Ioo (-ε) ε, f e = Real.sqrt (Sf G F (e, 0))) :
    DifferentiableAt ℝ (deriv f) 0 ∧
      (∫ t in (0 : ℝ)..1, Phi G F κ t) ≤ f 0 * deriv (deriv f) 0 := by
  have h0 : (0 : ℝ) ∈ Ioo (-ε) ε := ⟨by linarith, hε⟩
  have hq0 := hbox 0 h0 0 ⟨le_rfl, zero_le_one⟩
  have hq1 := hbox 0 h0 1 ⟨zero_le_one, le_rfl⟩
  set L2 := Sf G F (0, 0) with hL2
  set A := (1 / 2) * fderiv ℝ (Sf G F) (0, 0) (1, 0) with hA
  set Ψ : ℝ → ℝ := fun e => Pf G F (e, 1) - Pf G F (e, 0) with hΨ
  have hΨ2 := H.hasDerivAt_Psi h1 h0' hq1 hq0
  have hΨ0 : Ψ 0 = A := H.Pf_diff_eq hbox h0
  -- derivative of the energy
  have hs : ∀ e ∈ Ioo (-ε) ε, HasDerivAt (fun e' => Sf G F (e', 0)) (2 * Ψ e) e := by
    intro e he
    have := (H.hasDerivAt_energy hbox he).const_mul 2
    convert this using 1
    · funext e'; ring
  have hspos : ∀ᶠ e in 𝓝 (0 : ℝ), 0 < Sf G F (e, 0) :=
    (hs 0 h0).continuousAt.eventually (lt_mem_nhds hpos)
  have hf0 : f 0 = Real.sqrt L2 := hf 0 h0
  have hfpos : 0 < f 0 := by rw [hf0]; exact Real.sqrt_pos.mpr hpos
  have hfd : ∀ᶠ e in 𝓝 (0 : ℝ), HasDerivAt f (Ψ e / f e) e := by
    filter_upwards [Ioo_mem_nhds h0.1 h0.2, hspos] with e he hse
    have h2 := (hs e he).sqrt hse.ne'
    have hev : f =ᶠ[𝓝 e] fun e' => Real.sqrt (Sf G F (e', 0)) := by
      filter_upwards [Ioo_mem_nhds he.1 he.2] with e' he'
      exact hf e' he'
    have h3 := h2.congr_of_eventuallyEq hev
    convert h3 using 1
    rw [hf e he]
    have : 0 < Real.sqrt (Sf G F (e, 0)) := Real.sqrt_pos.mpr hse
    field_simp
  have hdf : deriv f =ᶠ[𝓝 (0 : ℝ)] fun e => Ψ e / f e := by
    filter_upwards [hfd] with e he using he.deriv
  have hf'0 : HasDerivAt f (Ψ 0 / f 0) 0 := hfd.self_of_nhds
  have hq := hΨ2.div hf'0 hfpos.ne'
  have hdd : HasDerivAt (deriv f) _ 0 := hq.congr_of_eventuallyEq hdf
  refine ⟨hdd.differentiableAt, ?_⟩
  rw [hdd.deriv]
  have hf0sq : f 0 ^ 2 = L2 := by rw [hf0]; exact Real.sq_sqrt hpos.le
  -- the lower bound on the second variation
  have hφ : ContinuousOn (fun t => Phi G F κ t + A ^ 2 / L2) (Icc 0 1) :=
    (H.Phi_cont hε hbox κ).add continuousOn_const
  have hbd : ∀ t ∈ Ioo (0 : ℝ) 1, Phi G F κ t + A ^ 2 / L2 ≤
      gIn G (F (0, t)) (covd G F (0, 1) (pe F) (0, t)) (covd G F (0, 1) (pe F) (0, t)) +
        gIn G (F (0, t)) (pe F (0, t)) (riem G (F (0, t)) (pt F (0, t)) (pe F (0, t)) (pt F (0, t))) :=
    fun t ht => H.Phi_le hε hbox hpos hcurv ht
  have hSV := H.second_variation hφ hbd (fun t ht => hbox 0 h0 t ht)
  have hint : (∫ t in (0 : ℝ)..1, (Phi G F κ t + A ^ 2 / L2)) =
      (∫ t in (0 : ℝ)..1, Phi G F κ t) + A ^ 2 / L2 := by
    rw [intervalIntegral.integral_add ((H.Phi_cont hε hbox κ).intervalIntegrable_of_Icc zero_le_one)
      intervalIntegrable_const]
    simp
  rw [hint] at hSV
  have hP : Pf G F (0, 1) - Pf G F (0, 0) = A := hΨ0
  rw [hP, hΨ0]
  have e1 : f 0 * (((Qf G F (0, 1) - Qf G F (0, 0)) * f 0 - A * (A / f 0)) / f 0 ^ 2) =
      (Qf G F (0, 1) - Qf G F (0, 0)) - A ^ 2 / L2 := by
    rw [← hf0sq]
    field_simp
  rw [e1]
  linarith

end GeoFam

end LocalCalderon.Thm21.Geom.Idx
