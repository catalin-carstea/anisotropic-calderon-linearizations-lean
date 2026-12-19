module

public import Proof.LocalCalderon.CollarD4IdxCore
public import Proof.LocalCalderon.CollarD4IdxLower
public import Proof.LocalCalderon.CollarD4IdxGeo
import Mathlib

/-! # D4 index bound: the index estimate for a minimizing geodesic family

`index_of_family` combines the second variation of length (`ell_second`), the
one-dimensional lower bound (`CurveOK.lower_bound`) and `prodHess` as a second derivative
(`deriv2_eq_prodHess`).  Its inputs are a smooth geodesic family whose lengths are the values
of `ell` along two curves starting along geodesics, and a parallel field along the central
geodesic. -/

@[expose] public section
noncomputable section
namespace LocalCalderon.Thm21.Geom.Idx
open Set Filter Topology MeasureTheory LocalCalderon.Thm21 LocalCalderon.Thm21.Geom.D1
open scoped ContDiff
open LocalCalderon.Thm21.Geom.Idx.GeoFam
variable {n : ℕ}

theorem deriv_prodMk_eq {α β : ℝ → E n} (hα : Differentiable ℝ α) (hβ : Differentiable ℝ β) :
    deriv (fun e => (α e, β e)) = fun e => (deriv α e, deriv β e) :=
  funext fun e => ((hα e).hasDerivAt.prodMk (hβ e).hasDerivAt).deriv

theorem gIn_sub_comm (G : MetricField n) (x a b : E n) :
    gIn G x (a - b) (a - b) = gIn G x (b - a) (b - a) := by
  rw [← neg_sub b a, cc_gIn_neg_left, cc_gIn_neg_right, neg_neg]

/-- **Index estimate for a minimizing geodesic family.** -/
theorem index_of_family {G : MetricField n} {F : ℝ × ℝ → E n} {N : Set (ℝ × ℝ)}
    (H : GeoFam G F N) {ε : ℝ} (hε : 0 < ε)
    (hbox : ∀ e ∈ Ioo (-ε) ε, ∀ t ∈ Icc (0 : ℝ) 1, (e, t) ∈ N)
    (hc : CurveOK G (fun t => F (0, t)))
    {ell : P n → ℝ} {p : P n} (hℓ : ContDiffAt ℝ 2 ell p)
    {α β : ℝ → E n} (hα : ContDiff ℝ ∞ α) (hβ : ContDiff ℝ ∞ β)
    (hFα : ∀ e, F (e, 1) = α e) (hFβ : ∀ e, F (e, 0) = β e)
    (hα0 : α 0 = p.1) (hβ0 : β 0 = p.2) {U V : E n} (hU : deriv α 0 = U) (hV : deriv β 0 = V)
    (hU2 : deriv (deriv α) 0 = -chr G p.1 U U) (hV2 : deriv (deriv β) 0 = -chr G p.2 V V)
    (hf : ∀ e ∈ Ioo (-ε) ε, ell (α e, β e) = Real.sqrt (Sf G F (e, 0)))
    (hpos : 0 < Sf G F (0, 0)) {κ : ℝ}
    (hcurv : ∀ t ∈ Icc (0 : ℝ) 1, ∀ W : E n, gIn G (F (0, t)) W (pt F (0, t)) = 0 →
      gIn G (F (0, t)) (riem G (F (0, t)) W (pt F (0, t)) (pt F (0, t))) W ≤
        -(κ * Sf G F (0, 0)) * gIn G (F (0, t)) W W)
    (hμ0 : 0 ≤ κ * Sf G F (0, 0)) (hμ1 : κ * Sf G F (0, 0) ≤ 1)
    (hpd : ∀ v : E n, gIn G p.2 v v = 0 → v = 0)
    {Z : ℝ → E n} (hZd : ∀ t ∈ Icc (0 : ℝ) 1, DifferentiableAt ℝ Z t)
    (hZp : ∀ t ∈ Icc (0 : ℝ) 1, cd G (fun t => F (0, t)) Z t = 0) (hZ1 : Z 1 = U) :
    (1 / 8) * (gIn G p.2
        ((Z 0 - (gIn G p.2 (Z 0) (pt F (0, 0)) / Sf G F (0, 0)) • pt F (0, 0)) -
          (V - (gIn G p.2 V (pt F (0, 0)) / Sf G F (0, 0)) • pt F (0, 0)))
        ((Z 0 - (gIn G p.2 (Z 0) (pt F (0, 0)) / Sf G F (0, 0)) • pt F (0, 0)) -
          (V - (gIn G p.2 V (pt F (0, 0)) / Sf G F (0, 0)) • pt F (0, 0))) +
      κ * Sf G F (0, 0) *
        (gIn G p.2 (Z 0 - (gIn G p.2 (Z 0) (pt F (0, 0)) / Sf G F (0, 0)) • pt F (0, 0))
            (Z 0 - (gIn G p.2 (Z 0) (pt F (0, 0)) / Sf G F (0, 0)) • pt F (0, 0)) +
          gIn G p.2 (V - (gIn G p.2 V (pt F (0, 0)) / Sf G F (0, 0)) • pt F (0, 0))
            (V - (gIn G p.2 V (pt F (0, 0)) / Sf G F (0, 0)) • pt F (0, 0)))) ≤
      ell p * prodHess G G ell p U V := by
  have hFd : Differentiable ℝ F := H.smooth.differentiable (by simp)
  have hpeC : ContDiff ℝ ∞ (pe F) := contDiff_pe H.smooth
  have hptC : ContDiff ℝ ∞ (pt F) := contDiff_pt H.smooth
  have hpeD : Differentiable ℝ (pe F) := hpeC.differentiable (by simp)
  have hptD : Differentiable ℝ (pt F) := hptC.differentiable (by simp)
  have hαd : Differentiable ℝ α := hα.differentiable (by simp)
  have hβd : Differentiable ℝ β := hβ.differentiable (by simp)
  have hαF : (fun s => F (s, 1)) = α := funext hFα
  have hβF : (fun s => F (s, 0)) = β := funext hFβ
  have h0 : (0 : ℝ) ∈ Ioo (-ε) ε := ⟨by linarith, hε⟩
  have hI0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have hI1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hF00 : F (0, 0) = p.2 := by rw [hFβ, hβ0]
  have hF01 : F (0, 1) = p.1 := by rw [hFα, hα0]
  have hpe0 : pe F (0, 0) = V := by rw [pe_slice (hFd _), hβF, hV]
  have hpe1 : pe F (0, 1) = U := by rw [pe_slice (hFd _), hαF, hU]
  have hsl : ∀ {Q : ℝ × ℝ → E n}, Differentiable ℝ Q → ∀ t,
      deriv (fun s => Q (0, s)) t = pt Q (0, t) := fun hQ t => (pt_slice (hQ _)).symm
  have hcurve : ContDiff ℝ ∞ (fun t : ℝ => ((0 : ℝ), t)) := contDiff_const.prodMk contDiff_id
  -- endpoint covariant conditions
  have hpepe : ∀ t, fderiv ℝ (pe F) (0, t) (1, 0) = deriv (deriv (fun s => F (s, t))) 0 := by
    intro t
    show pe (pe F) (0, t) = _
    rw [pe_slice (hpeD _), pe_slice_fun hFd t]
  have hcov1 : covd G F (1, 0) (pe F) (0, 1) = 0 := by
    show fderiv ℝ (pe F) (0, 1) (1, 0) + chr G (F (0, 1)) (fderiv ℝ F (0, 1) (1, 0))
      (pe F (0, 1)) = 0
    rw [hpepe, hαF, hU2, show fderiv ℝ F (0, 1) (1, 0) = pe F (0, 1) from rfl, hpe1, hF01]
    simp
  have hcov0 : covd G F (1, 0) (pe F) (0, 0) = 0 := by
    show fderiv ℝ (pe F) (0, 0) (1, 0) + chr G (F (0, 0)) (fderiv ℝ F (0, 0) (1, 0))
      (pe F (0, 0)) = 0
    rw [hpepe, hβF, hV2, show fderiv ℝ F (0, 0) (1, 0) = pe F (0, 0) from rfl, hpe0, hF00]
    simp
  -- the second variation and the Hessian
  obtain ⟨-, hII⟩ := H.ell_second hε hbox hpos hcov1 hcov0 hcurv (fun e => ell (α e, β e)) hf
  have hσ : ContDiff ℝ 2 (fun e => (α e, β e)) := (hα.prodMk hβ).of_le (by simp)
  have hdα : Differentiable ℝ (deriv α) :=
    (contDiff_infty_iff_deriv.mp hα).2.differentiable (by simp)
  have hdβ : Differentiable ℝ (deriv β) :=
    (contDiff_infty_iff_deriv.mp hβ).2.differentiable (by simp)
  have hd2 : deriv (deriv (fun e => ell (α e, β e))) 0 = prodHess G G ell p U V :=
    deriv2_eq_prodHess G G hℓ hσ (Prod.ext hα0 hβ0) U V
      (by rw [deriv_prodMk_eq hαd hβd]; exact Prod.ext hU hV)
      (by rw [deriv_prodMk_eq hαd hβd, deriv_prodMk_eq hdα hdβ]; exact Prod.ext hU2 hV2)
  have hII' : (∫ t in (0 : ℝ)..1, Phi G F κ t) ≤ ell p * prodHess G G ell p U V := by
    calc (∫ t in (0 : ℝ)..1, Phi G F κ t)
        ≤ (fun e => ell (α e, β e)) 0 * deriv (deriv (fun e => ell (α e, β e))) 0 := hII
      _ = ell p * prodHess G G ell p U V := by
        rw [hd2]
        simp only [hα0, hβ0, Prod.mk.eta]
  -- `⟨Y, X⟩` is affine along the central geodesic
  set S := Sf G F (0, 0) with hS
  set A := (1 / 2) * fderiv ℝ (Sf G F) (0, 0) (1, 0) with hA
  have hPlin : ∀ t ∈ Icc (0 : ℝ) 1, Pf G F (0, t) = Pf G F (0, 0) + A * t := by
    have hd : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt (fun t => Pf G F (0, t) - A * t) 0 t := by
      intro t ht
      have hq := hbox 0 h0 t ht
      have h1 := hasDerivAt_slice_t (H.Pf_diff hq)
      rw [H.Pf_t_eq hq, H.Sf_e_const hbox h0 ht] at h1
      exact (h1.sub ((hasDerivAt_id' t).const_mul A)).congr_deriv (by simp [hA])
    have hcont : ContinuousOn (fun t => Pf G F (0, t) - A * t) (Icc 0 1) :=
      fun t ht => (hd t ht).continuousAt.continuousWithinAt
    intro t ht
    have := constant_of_has_deriv_right_zero hcont
      (fun s hs => (hd s (Ico_subset_Icc_self hs)).hasDerivWithinAt) t ht
    simp only [mul_zero, sub_zero] at this
    linarith
  -- the normal part of the variation field, extended smoothly
  set φ : ℝ → ℝ := fun t => (Pf G F (0, 0) + A * t) / S with hφ
  set W' : ℝ → E n := fun t => pe F (0, t) - φ t • pt F (0, t) with hW'
  have hφd : ∀ t, HasDerivAt φ (A / S) t := by
    intro t
    exact ((((hasDerivAt_id' t).const_mul A).const_add (Pf G F (0, 0))).div_const S).congr_deriv
      (by simp)
  have hYd : ∀ t, DifferentiableAt ℝ (fun t => pe F (0, t)) t := fun t =>
    (hpeD _).comp t (hcurve.differentiable (by simp) t)
  have hXd : ∀ t, DifferentiableAt ℝ (fun t => pt F (0, t)) t := fun t =>
    (hptD _).comp t (hcurve.differentiable (by simp) t)
  have hW'C : ContDiff ℝ 1 W' := by
    have hφC : ContDiff ℝ ∞ φ :=
      (contDiff_const.add (contDiff_const.mul contDiff_id)).div_const S
    exact ((hpeC.comp hcurve).sub (hφC.smul (hptC.comp hcurve))).of_le (by simp)
  have hcdW : ∀ t ∈ Icc (0 : ℝ) 1, cd G (fun t => F (0, t)) W' t =
      covd G F (0, 1) (pe F) (0, t) - (A / S) • pt F (0, t) := by
    intro t ht
    have hq := hbox 0 h0 t ht
    have hderW : deriv W' t = pt (pe F) (0, t) - (φ t • pt (pt F) (0, t) + (A / S) • pt F (0, t)) := by
      have h := ((hYd t).hasDerivAt.sub ((hφd t).smul (hXd t).hasDerivAt))
      rw [hsl hpeD, hsl hptD] at h
      exact h.deriv
    have hgeo := H.geod _ hq
    unfold cd covd
    rw [hderW, hsl hFd, eq_neg_of_add_eq_zero_left hgeo]
    simp only [hW', cc_chr_sub_right, cc_chr_smul_right]
    show _ = pt (pe F) (0, t) + chr G (F (0, t)) (pt F (0, t)) (pe F (0, t)) - (A / S) • pt F (0, t)
    rw [smul_neg]
    abel
  have hsym : ∀ t ∈ Icc (0 : ℝ) 1, (G (F (0, t))).transpose = G (F (0, t)) := fun t ht =>
    (H.metric _ (hbox 0 h0 t ht)).2.2.self_of_nhds
  have hDW : ContinuousOn (cd G (fun t => F (0, t)) W') (Icc 0 1) := by
    have hcont : ContinuousOn
        (fun t => covd G F (0, 1) (pe F) (0, t) - (A / S) • pt F (0, t)) (Icc 0 1) := by
      intro t ht
      have hq := hbox 0 h0 t ht
      have h1 : ContinuousAt (fun t => covd G F (0, 1) (pe F) (0, t)) t :=
        (H.covd_diff hq hpeC (0, 1)).continuousAt.comp
          (hcurve.continuous.continuousAt (x := t))
      have h2 : ContinuousAt (fun t => covd G F (0, 1) (pe F) (0, t) - (A / S) • pt F (0, t)) t :=
        h1.sub ((hXd t).continuousAt.const_smul (A / S))
      exact h2.continuousWithinAt
    exact hcont.congr (fun t ht => hcdW t ht)
  -- the one-dimensional lower bound
  obtain ⟨Zt, hZtC, hZtp, hZt1⟩ := exists_parallel G (fun t => F (0, t)) hI1 hc.cont (W' 1)
  have hLB := hc.lower_bound hsym hW'C hDW hZtC hZtp hZt1 hμ0 hμ1
  have hPhi : ∀ t ∈ Icc (0 : ℝ) 1, Phi G F κ t =
      gIn G (F (0, t)) (cd G (fun t => F (0, t)) W' t) (cd G (fun t => F (0, t)) W' t) +
        κ * S * gIn G (F (0, t)) (W' t) (W' t) := by
    intro t ht
    rw [hcdW t ht]
    have hWt : W' t = pe F (0, t) - (Pf G F (0, t) / S) • pt F (0, t) := by
      simp only [hW', hφ, hPlin t ht]
    rw [hWt]
    rfl
  have hint : (∫ t in (0 : ℝ)..1, Phi G F κ t) =
      (∫ t in (0 : ℝ)..1, gIn G (F (0, t)) (cd G (fun t => F (0, t)) W' t)
        (cd G (fun t => F (0, t)) W' t)) +
        κ * S * ∫ t in (0 : ℝ)..1, gIn G (F (0, t)) (W' t) (W' t) := by
    rw [intervalIntegral.integral_congr (fun t ht => hPhi t (by
      rwa [uIcc_of_le zero_le_one] at ht))]
    have hW'c : ContinuousOn W' (Icc 0 1) := hW'C.continuous.continuousOn
    have hi1 : IntervalIntegrable (fun s => gIn G (F (0, s)) (cd G (fun t => F (0, t)) W' s)
        (cd G (fun t => F (0, t)) W' s)) volume 0 1 :=
      (hc.continuousOn_gIn hDW hDW).intervalIntegrable_of_Icc zero_le_one
    have hi2 : IntervalIntegrable (fun s => κ * S * gIn G (F (0, s)) (W' s) (W' s)) volume 0 1 :=
      ((hc.continuousOn_gIn hW'c hW'c).intervalIntegrable_of_Icc zero_le_one).const_mul (κ * S)
    rw [intervalIntegral.integral_add hi1 hi2, intervalIntegral.integral_const_mul]
  -- identification of the endpoint values
  set X0 := pt F (0, 0) with hX0
  set q := Pf G F (0, 0) + A with hq
  have hW0 : W' 0 = V - (gIn G p.2 V X0 / S) • X0 := by
    simp only [hW', hφ, mul_zero, add_zero, Pf, hpe0, hF00]
    rfl
  have hW1 : W' 1 = U - (q / S) • pt F (0, 1) := by
    simp only [hW', hφ, mul_one, hpe1]
    rfl
  have hXp : ∀ t ∈ Icc (0 : ℝ) 1, cd G (fun t => F (0, t)) (fun t => pt F (0, t)) t = 0 := by
    intro t ht
    unfold cd
    rw [hsl hptD, hsl hFd]
    exact H.geod _ (hbox 0 h0 t ht)
  set D : ℝ → E n := fun t => Zt t - Z t + (q / S) • pt F (0, t) with hD
  have hZtd : ∀ t, DifferentiableAt ℝ Zt t := fun t => hZtC.differentiable (by simp) t
  have hDd : ∀ t ∈ Icc (0 : ℝ) 1, DifferentiableAt ℝ D t := fun t ht => by
    have h3 : DifferentiableAt ℝ (fun t => (q / S) • pt F (0, t)) t := (hXd t).const_smul (q / S)
    exact ((hZtd t).sub (hZd t ht)).add h3
  have hDp : ∀ t ∈ Icc (0 : ℝ) 1, cd G (fun t => F (0, t)) D t = 0 := by
    intro t ht
    have e1 : cd G (fun t => F (0, t)) Zt t = 0 := hZtp t ht
    have e2 := hZp t ht
    have e3 := hXp t ht
    unfold cd at e1 e2 e3 ⊢
    have hderD : deriv D t = deriv Zt t - deriv Z t +
        (q / S) • deriv (fun t => pt F (0, t)) t := by
      have := (((hZtd t).hasDerivAt.sub (hZd t ht).hasDerivAt).add
        ((hXd t).hasDerivAt.const_smul (q / S)))
      exact this.deriv
    rw [hderD]
    simp only [hD, cc_chr_add_right, cc_chr_sub_right, cc_chr_smul_right]
    calc _ = (deriv Zt t + chr G (F (0, t)) (deriv (fun t => F (0, t)) t) (Zt t)) -
          (deriv Z t + chr G (F (0, t)) (deriv (fun t => F (0, t)) t) (Z t)) +
          (q / S) • (deriv (fun t => pt F (0, t)) t + chr G (F (0, t))
            (deriv (fun t => F (0, t)) t) (pt F (0, t))) := by
          rw [smul_add]; abel
      _ = 0 := by rw [e1, e2, e3]; simp
  have hD1 : D 1 = 0 := by
    simp only [hD, hZt1, hW1, hZ1]
    abel
  have hD0 : D 0 = 0 := by
    have := hc.par_gIn_const hDd hDd hDp hDp hI1
    rw [hD1, show gIn G (F (0, 1)) (0 : E n) 0 = 0 by simp [gIn, gInner], hF00] at this
    exact hpd _ this.symm
  have hZt0 : Zt 0 = Z 0 - (q / S) • X0 := by
    rw [← sub_eq_zero, ← hD0]
    simp only [hD, hX0]
    abel
  have hZX : gIn G p.2 (Z 0) X0 = q := by
    have := hc.par_gIn_const (fun t ht => hZd t ht) (fun t _ => hXd t) hZp hXp hI1
    beta_reduce at this
    rw [hZ1, hF00, ← hX0] at this
    have hP1 := hPlin 1 hI1
    rw [mul_one] at hP1
    rw [← this, hq, ← hP1]
    simp only [Pf, hpe1]
  have hnorm1 : gIn G (F (0, 1)) (W' 1) (W' 1) = gIn G p.2 (Zt 0) (Zt 0) := by
    have := hc.par_gIn_const (fun t _ => hZtd t) (fun t _ => hZtd t) hZtp hZtp hI1
    beta_reduce at this
    rw [← hZt1, this, hF00]
  have hUp : Z 0 - (gIn G p.2 (Z 0) X0 / S) • X0 = Zt 0 := by rw [hZX, hZt0]
  rw [hUp, ← hW0, gIn_sub_comm]
  beta_reduce at hLB
  rw [hF00, hnorm1] at hLB
  rw [hint] at hII'
  nlinarith [hLB, hII']

end LocalCalderon.Thm21.Geom.Idx
