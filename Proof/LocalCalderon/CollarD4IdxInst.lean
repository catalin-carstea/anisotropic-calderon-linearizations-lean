module

public import Proof.LocalCalderon.CollarD4IdxAsm
public import Proof.LocalCalderon.CollarD4IdxFam
public import Proof.LocalCalderon.CollarD4IdxColl
public import Proof.LocalCalderon.CollarD4IdxCurv
public import Proof.LocalCalderon.CollarD4IdxPt
public import Proof.LocalCalderon.CollarD4XExp
import Proof.LocalCalderon.CollarD4Comp
import Proof.LocalCalderon.CollarD1Rays
import Proof.LocalCalderon.PropGermStrict
import Mathlib

/-! # D4 index bound: one instance

`index_instance` proves the index estimate for one collar, one near pair and one joining
geodesic, from the rescaled geometry at `y`, the shooting data of the rescaled metric and the
curvature bound. -/

@[expose] public section
noncomputable section
namespace LocalCalderon.Thm21.Geom.Idx
open Set Filter Topology Metric MeasureTheory LocalCalderon.Thm21 LocalCalderon.Thm21.Geom.D1
  LocalCalderon.Thm21.Geom.D4X LocalCalderon.Thm21.Geom.D4Local
open scoped ContDiff
open LocalCalderon.Thm21.Geom.Idx.GeoFam
variable {n : ℕ}

/-- A geodesic of the collar metric has constant speed, and its length is that speed. -/
theorem geod_speed (C : Collar n) (m : ℕ) {s : ℝ} (hs : 0 < s) {c : ℝ → E n}
    (hc : IsGeod (C.h m s 0) c) (hcΩ : ∀ t ∈ Icc (0 : ℝ) 1, c t ∈ C.Ωc) :
    (∀ t ∈ Icc (0 : ℝ) 1, gIn (C.h m s 0) (c t) (deriv c t) (deriv c t) =
      gIn (C.h m s 0) (c 0) (deriv c 0) (deriv c 0)) ∧
    curveLen (C.h m s 0) c = Real.sqrt (gIn (C.h m s 0) (c 0) (deriv c 0) (deriv c 0)) := by
  have hok := h_curveOK C m hs (fun t ht => (hc t ht).1) hcΩ
  have hdd : ∀ t ∈ Icc (0 : ℝ) 1, DifferentiableAt ℝ (deriv c) t := fun t ht => by
    have := (hc t ht).1.fderiv_right (m := 1) (by norm_num)
    exact (this.clm_apply contDiffAt_const).differentiableAt (by norm_num)
  have hcd : ∀ t ∈ Icc (0 : ℝ) 1, cd (C.h m s 0) c (deriv c) t = 0 := fun t ht => (hc t ht).2
  have hconst : ∀ t ∈ Icc (0 : ℝ) 1, gIn (C.h m s 0) (c t) (deriv c t) (deriv c t) =
      gIn (C.h m s 0) (c 0) (deriv c 0) (deriv c 0) := fun t ht =>
    hok.par_gIn_const hdd hdd hcd hcd ht
  refine ⟨hconst, ?_⟩
  unfold curveLen
  rw [intervalIntegral.integral_congr (g := fun _ =>
    Real.sqrt (gIn (C.h m s 0) (c 0) (deriv c 0) (deriv c 0))) (fun t ht => by
      rw [uIcc_of_le zero_le_one] at ht
      simp only [gNorm, hconst t ht])]
  simp

theorem deriv_aff_comp (y : E n) (b : ℝ) (c : ℝ → E n) :
    deriv (fun s => aff y b (c s)) = fun s => b • deriv c s := by
  funext s
  simp only [aff]
  rw [deriv_fun_const_smul_field, deriv_sub_const]

theorem sqrt_gIn_rescale {h k : MetricField n} {y : E n} {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hr : IsRescale h k y a b) (z v : E n) :
    Real.sqrt (gIn h z (b⁻¹ • v) (b⁻¹ • v)) = (a * b)⁻¹ * gNorm k (aff y b z) v := by
  rw [gIn_rescale hr, Construct.gIn_smul_smul,
    show (a ^ 2)⁻¹ * ((b⁻¹) ^ 2 * gIn k (aff y b z) v v) =
      ((a * b)⁻¹) ^ 2 * gIn k (aff y b z) v v by field_simp,
    Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity), gNorm]

theorem gIn_proj (G : MetricField n) (x W X : E n) (hS : 0 < gIn G x X X) :
    gIn G x W ((gNorm G x X)⁻¹ • X) • ((gNorm G x X)⁻¹ • X) =
      (gIn G x W X / gIn G x X X) • X := by
  rw [cc_gIn_smul_right, smul_smul, gNorm]
  congr 1
  have h1 := Real.sq_sqrt hS.le
  have h2 : Real.sqrt (gIn G x X X) ≠ 0 := (Real.sqrt_pos.mpr hS).ne'
  field_simp
  rw [h1]
  ring

/-- **The index estimate for one instance.** -/
theorem index_instance (K : ℕ → ℝ) (C : Collar n) (hC : C.Bounded K) {m : ℕ} (hm1 : m1 K ≤ m)
    {s : ℝ} (hs : s ∈ Ioc (0 : ℝ) 1) {p : P n} (hp : p ∈ C.Near m s) {Λ : ℝ} {B : ℕ → ℝ}
    (hΛ : 0 < Λ) (G : ScaledGeom C m s p.2 Λ B (bS K C m s p.2)) {δ r : ℝ} (hδ : 0 < δ)
    {γ : (E n × E n) × ℝ → E n} (hγ : ContDiff ℝ ∞ γ)
    (H : ShootClauses δ r (kS K C m s p.2) γ)
    (hξ1 : 8 * Λ * ‖aff p.2 (bS K C m s p.2) p.1‖ < 1)
    (hξδ : 8 * Λ * ‖aff p.2 (bS K C m s p.2) p.1‖ < δ)
    (hξr : 2 * ‖aff p.2 (bS K C m s p.2) p.1‖ < r)
    (hξ4 : ‖aff p.2 (bS K C m s p.2) p.1‖ ≤ 1 / 4)
    (hdB : 0 < dB (kS K C m s p.2) (aff p.2 (bS K C m s p.2) p.1, 0))
    (hBG : ContDiffAt ℝ ∞ (dB (kS K C m s p.2)) (aff p.2 (bS K C m s p.2) p.1, 0))
    (hgerm : C.ell m s =ᶠ[𝓝 p] fun q => (C.r m s p.2 * bS K C m s p.2)⁻¹ *
      dB (kS K C m s p.2) (aff p.2 (bS K C m s p.2) q.1, aff p.2 (bS K C m s p.2) q.2))
    {cK : ℝ} (hcK : ∀ x ∈ C.Band, ∀ U X : E n, gIn C.g x U X = 0 →
      gIn (C.h m s 0) x (riem (C.h m s 0) x U X X) U ≤
        -(cK * (C.r m s x ^ 2 * C.β m s x)) * gIn (C.h m s 0) x X X * gIn (C.h m s 0) x U U)
    {c₁ : ℝ} (hc₁0 : 0 < c₁) (hc₁1 : c₁ ≤ 1) (hc₁K : c₁ * Real.exp 2 ^ 2 * 3 ≤ 2 * cK)
    {γc : ℝ → E n} (hγc : IsGeod (C.h m s 0) γc) (hγ0 : γc 0 = p.2) (hγ1 : γc 1 = p.1)
    (hγΩ : ∀ t ∈ Icc (0 : ℝ) 1, γc t ∈ C.Ωc) (hlen : curveLen (C.h m s 0) γc = C.ell m s p)
    (U V : E n) {Z : ℝ → E n} (hZ : IsPar (C.h m s 0) γc Z) (hZ1 : Z 1 = U) :
    let hy := C.h m s 0
    let y := p.2
    let T := (gNorm hy y (deriv γc 0))⁻¹ • deriv γc 0
    let Up := Z 0 - gIn hy y (Z 0) T • T
    let Vp := V - gIn hy y V T • T
    c₁ / 8 * (gIn hy y (Up - Vp) (Up - Vp) +
        C.ell m s p ^ 2 * C.r m s y ^ 2 * C.β m s y * (gIn hy y Up Up + gIn hy y Vp Vp)) ≤
      C.ell m s p * prodHess hy hy (C.ell m s) p U V := by
  intro hy y T Up Vp
  -- notation
  set h := C.h m s 0 with hh
  set b := bS K C m s p.2 with hbdef
  set a := C.r m s p.2 with hadef
  set k := kS K C m s p.2 with hkdef
  set x := p.1 with hxdef
  set ξ0 := aff p.2 b p.1 with hξ0
  set ℓ := C.ell m s p with hℓdef
  have hs0 : 0 < s := hs.1
  have ha : 0 < a := G.a_pos
  have hb : 0 < b := G.b_pos
  have hr : IsRescale h k p.2 a b := isRescale_kS K C m s p.2 ha.ne' hb.ne'
  have hyY : p.2 ∈ C.Y := hp.1
  have hyΩ : p.2 ∈ C.Ωc := hγ0 ▸ hγΩ 0 ⟨le_rfl, zero_le_one⟩
  have hI0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have hI1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  -- differentiability of the rescaled metric
  have hkd : ∀ ξ : E n, p.2 + b⁻¹ • ξ ∈ C.Ωc → ∀ i l,
      DifferentiableAt ℝ (fun ξ => k ξ i l) ξ := by
    intro ξ hξ i l
    have hO : IsOpen ((fun ξ : E n => p.2 + b⁻¹ • ξ) ⁻¹' (C.Ωc : Set (E n))) :=
      C.Ωc.isOpen.preimage (by fun_prop)
    exact ((entry_contDiffOn C hs0 p.2 b i l).contDiffAt (hO.mem_nhds hξ)).differentiableAt
      (by simp)
  have hkdB : ∀ ξ ∈ ball (0 : E n) 1, ∀ i l, DifferentiableAt ℝ (fun ξ => k ξ i l) ξ :=
    fun ξ hξ => hkd ξ (G.sub hξ)
  -- the length in the rescaled ball
  have hℓ : ℓ = (a * b)⁻¹ * dB k (ξ0, 0) := by
    have := hgerm.self_of_nhds
    simpa only [aff_self] using this
  have hℓpos : 0 < ℓ := by rw [hℓ]; exact mul_pos (inv_pos.mpr (mul_pos ha hb)) hdB
  -- the speed of `γc`
  obtain ⟨hconst, hlen'⟩ := geod_speed C m hs0 hγc hγΩ
  set S0 := gIn h (γc 0) (deriv γc 0) (deriv γc 0) with hS0
  have hS0nn : 0 ≤ S0 := h_nonneg C m hs0 (hγΩ 0 hI0) _
  have hS0ℓ : S0 = ℓ ^ 2 := by
    rw [← hlen, hlen', Real.sq_sqrt hS0nn]
  -- a bound for `dB` from the shooting data at the origin
  have hk0 : ‖(0 : E n)‖ ≤ 1 / 4 := by simp
  obtain ⟨w0, hw0, -, -, hcd0, hw0b⟩ := (H 0 hk0).2.2.2 ξ0 (by
    rw [mem_ball, dist_zero_right]; linarith [norm_nonneg ξ0])
  have hdBle : dB k (ξ0, 0) ≤ 2 * Real.sqrt Λ * ‖ξ0‖ := by
    rw [dB_comm]
    change cdist k (ball 0 1) 0 ξ0 ≤ _
    rw [hcd0, gNorm]
    have hup := (G.ell 0 (by simp) (δ • w0)).2
    have h1 : Real.sqrt (gIn k 0 (δ • w0) (δ • w0)) ≤ Real.sqrt (Λ * ‖δ • w0‖ ^ 2) :=
      Real.sqrt_le_sqrt hup
    rw [Real.sqrt_mul hΛ.le, Real.sqrt_sq (norm_nonneg _)] at h1
    rw [sub_zero] at hw0b
    calc _ ≤ Real.sqrt Λ * ‖δ • w0‖ := h1
      _ ≤ Real.sqrt Λ * (2 * ‖ξ0‖) := by gcongr
      _ = 2 * Real.sqrt Λ * ‖ξ0‖ := by ring
  have hdBsq : dB k (ξ0, 0) ^ 2 ≤ 4 * Λ * ‖ξ0‖ ^ 2 := by
    have h0 : 0 ≤ dB k (ξ0, 0) := hdB.le
    have := pow_le_pow_left₀ h0 hdBle 2
    rw [mul_pow, mul_pow, Real.sq_sqrt hΛ.le] at this
    linarith
  -- the rescaled geodesic
  set c := fun t => aff p.2 b (γc t) with hc
  have hcd : deriv c = fun t => b • deriv γc t := deriv_aff_comp p.2 b γc
  have hcgeo : ∀ t ∈ Icc (0 : ℝ) 1, ContDiffAt ℝ 2 c t ∧
      deriv (deriv c) t + chr k (c t) (deriv c t) (deriv c t) = 0 := by
    intro t ht
    refine ⟨((hγc t ht).1.sub contDiffAt_const).const_smul b, ?_⟩
    have hk' : ∀ i l, DifferentiableAt ℝ (fun ξ => k ξ i l) (aff p.2 b (γc t)) :=
      hkd _ (by rw [back_aff p.2 hb.ne']; exact hγΩ t ht)
    rw [geod_rescale_eq ha.ne' hb.ne' hr γc t hk', (hγc t ht).2, smul_zero]
  have hspeed : ∀ t ∈ Icc (0 : ℝ) 1,
      Λ * gIn k (c t) (deriv c t) (deriv c t) ≤ (2 * Λ * ‖ξ0‖) ^ 2 := by
    intro t ht
    have e1 : gIn k (c t) (deriv c t) (deriv c t) = dB k (ξ0, 0) ^ 2 := by
      rw [hcd, Construct.gIn_smul_smul]
      have := gIn_rescale hr (γc t) (deriv γc t) (deriv γc t)
      rw [hconst t ht, hS0ℓ] at this
      have e2 : gIn k (aff p.2 b (γc t)) (deriv γc t) (deriv γc t) = a ^ 2 * ℓ ^ 2 := by
        rw [this]; field_simp
      change b ^ 2 * gIn k (aff p.2 b (γc t)) (deriv γc t) (deriv γc t) = _
      rw [e2, hℓ]
      field_simp
    rw [e1]
    calc Λ * dB k (ξ0, 0) ^ 2 ≤ Λ * (4 * Λ * ‖ξ0‖ ^ 2) := mul_le_mul_of_nonneg_left hdBsq hΛ.le
      _ = (2 * Λ * ‖ξ0‖) ^ 2 := by ring
  have hM0 : 0 ≤ 2 * Λ * ‖ξ0‖ := by positivity
  obtain ⟨hcb, w1, hw1, hcw1⟩ := curve_eq_shoot hΛ hδ G.smooth G.symm G.ell H hcgeo
    (by simp only [hc, hγ0, aff_self]) hM0 (by linarith) (by linarith) hspeed
  -- the endpoint curves
  set Γx := chr h x U U with hΓx
  set Γy := chr h p.2 V V with hΓy
  set N := ‖U‖ + ‖Γx‖ + (‖V‖ + ‖Γy‖) with hN
  have hN0 : 0 ≤ N := by positivity
  set ε₁ := min (1 / 8 : ℝ) (r / 4) with hε₁
  have hr0 : 0 < r := by linarith [norm_nonneg ξ0]
  have hε₁0 : 0 < ε₁ := lt_min (by norm_num) (by linarith)
  set η := min 1 (ε₁ / (b * (N + 1))) with hη
  have hη0 : 0 < η := lt_min one_pos (div_pos hε₁0 (mul_pos hb (by linarith)))
  have hη1 : η ≤ 1 := min_le_left _ _
  have hbηN : b * (η * N) ≤ ε₁ := by
    have h1 : η ≤ ε₁ / (b * (N + 1)) := min_le_right _ _
    have h2 : η * (b * (N + 1)) ≤ ε₁ := by
      rwa [le_div_iff₀ (mul_pos hb (by linarith))] at h1
    nlinarith
  set α := bendW η x U Γx with hα
  set β := bendW η p.2 V Γy with hβ
  set αt := fun e => aff p.2 b (α e) with hαt
  set βt := fun e => aff p.2 b (β e) with hβt
  have hαC : ContDiff ℝ ∞ α := bendW_contDiff η x U Γx
  have hβC : ContDiff ℝ ∞ β := bendW_contDiff η p.2 V Γy
  have hαtC : ContDiff ℝ ∞ αt := (hαC.sub contDiff_const).const_smul b
  have hβtC : ContDiff ℝ ∞ βt := (hβC.sub contDiff_const).const_smul b
  have hαn : ∀ e, ‖α e - x‖ ≤ η * (‖U‖ + ‖Γx‖) := bendW_norm hη0 hη1 x U Γx
  have hβn : ∀ e, ‖β e - p.2‖ ≤ η * (‖V‖ + ‖Γy‖) := bendW_norm hη0 hη1 p.2 V Γy
  have hβtb : ∀ e, ‖βt e‖ < 1 / 4 := by
    intro e
    have h1 : ‖βt e‖ = b * ‖β e - p.2‖ := by
      simp only [hβt, aff, norm_smul, Real.norm_of_nonneg hb.le]
    rw [h1]
    have h2 : b * ‖β e - p.2‖ ≤ b * (η * N) := by
      gcongr
      exact (hβn e).trans (by gcongr; simp only [hN]; linarith [norm_nonneg U, norm_nonneg Γx])
    have h3 : ε₁ ≤ 1 / 8 := min_le_left _ _
    linarith
  have hαβt : ∀ e, αt e ∈ ball (βt e) r := by
    intro e
    rw [mem_ball, dist_eq_norm]
    have h1 : αt e - βt e = b • (α e - x) + ξ0 - b • (β e - p.2) := by
      simp only [hαt, hβt, hξ0, aff, ← smul_sub, ← smul_add]
      congr 1; abel
    rw [h1]
    have h2 : ‖b • (α e - x) + ξ0 - b • (β e - p.2)‖ ≤
        b * ‖α e - x‖ + ‖ξ0‖ + b * ‖β e - p.2‖ := by
      calc ‖b • (α e - x) + ξ0 - b • (β e - p.2)‖
          ≤ ‖b • (α e - x) + ξ0‖ + ‖b • (β e - p.2)‖ := norm_sub_le _ _
        _ ≤ ‖b • (α e - x)‖ + ‖ξ0‖ + ‖b • (β e - p.2)‖ := by
          gcongr; exact norm_add_le _ _
        _ = b * ‖α e - x‖ + ‖ξ0‖ + b * ‖β e - p.2‖ := by
          rw [norm_smul, norm_smul, Real.norm_of_nonneg hb.le]
    have h3 : b * ‖α e - x‖ + b * ‖β e - p.2‖ ≤ b * (η * N) := by
      rw [← mul_add]
      gcongr
      calc ‖α e - x‖ + ‖β e - p.2‖ ≤ η * (‖U‖ + ‖Γx‖) + η * (‖V‖ + ‖Γy‖) :=
            add_le_add (hαn e) (hβn e)
        _ = η * N := by rw [hN]; ring
    have h4 : ε₁ ≤ r / 4 := min_le_right _ _
    linarith
  obtain ⟨W, hWC, hWp⟩ := family_inverse hγ H hαtC hβtC hβtb hαβt
  have hβt0 : βt 0 = 0 := by simp only [hβt, hβ, bendW_zero, aff_self]
  have hαt0 : αt 0 = ξ0 := by simp only [hαt, hα, bendW_zero, hξ0]; rfl
  have hW0 : W 0 = w1 := by
    refine (hWp 0).2.2.2.2 w1 hw1 ?_
    rw [hβt0, hαt0]
    have := hcw1 hI1
    simp only [hc, hγ1] at this
    exact this.symm
  -- the geodesic family
  set Fk : ℝ × ℝ → E n := fun q => γ ((βt q.1, W q.1), q.2) with hFk
  set F : ℝ × ℝ → E n := fun q => p.2 + b⁻¹ • Fk q with hF
  have hFkC : ContDiff ℝ ∞ Fk :=
    hγ.comp (((hβtC.comp contDiff_fst).prodMk (hWC.comp contDiff_fst)).prodMk contDiff_snd)
  have hFC : ContDiff ℝ ∞ F := contDiff_const.add (hFkC.const_smul _)
  have hFd : Differentiable ℝ F := hFC.differentiable (by simp)
  have hcl : ∀ e, ∀ t ∈ Ioo (-1 : ℝ) 2,
      ContDiffAt ℝ 2 (fun r => Fk (e, r)) t ∧
      deriv (deriv (fun r => Fk (e, r))) t +
        chr k (Fk (e, t)) (deriv (fun r => Fk (e, r)) t) (deriv (fun r => Fk (e, r)) t) = 0 ∧
      Fk (e, t) ∈ ball 0 (5 / 8) :=
    fun e => ((H (βt e) (hβtb e).le).1 (W e) (hWp e).1).1
  have hFk0 : ∀ e, Fk (e, 0) = βt e := fun e => ((H (βt e) (hβtb e).le).1 (W e) (hWp e).1).2.1
  have hFkd : ∀ e, HasDerivAt (fun t => Fk (e, t)) (δ • W e) 0 :=
    fun e => ((H (βt e) (hβtb e).le).1 (W e) (hWp e).1).2.2
  set Nset : Set (ℝ × ℝ) := univ ×ˢ Ioo (-1 : ℝ) 2 with hNset
  have hFkb : ∀ q ∈ Nset, Fk q ∈ ball (0 : E n) 1 := fun q hq =>
    ball_subset_ball (by norm_num) (hcl q.1 q.2 hq.2).2.2
  have hFΩ : ∀ q ∈ Nset, F q ∈ C.Ωc := fun q hq => G.sub (hFkb q hq)
  have hGF : GeoFam h F Nset := by
    refine ⟨isOpen_univ.prod isOpen_Ioo, hFC, fun q hq => ⟨fun i l =>
      h_contDiffAt C m hs0 (hFΩ q hq) i l, h_det C m hs0 (hFΩ q hq), h_symm C m hs0 (hFΩ q hq)⟩,
      ?_⟩
    rintro ⟨e, t⟩ hq
    have hptd : Differentiable ℝ (pt F) := (contDiff_pt hFC).differentiable (by simp)
    rw [pt_slice (F := pt F) (hptd (e, t)), pt_slice_fun hFd e, pt_slice (hFd (e, t))]
    have hback : (fun s => aff p.2 b (F (e, s))) = fun s => Fk (e, s) := by
      funext s; simp only [hF, aff_back p.2 hb.ne']
    have hk' : ∀ i l, DifferentiableAt ℝ (fun ξ => k ξ i l) (aff p.2 b (F (e, t))) := by
      rw [show aff p.2 b (F (e, t)) = Fk (e, t) by simp only [hF, aff_back p.2 hb.ne']]
      exact hkdB _ (hFkb _ hq)
    have := geod_rescale_eq ha.ne' hb.ne' hr (fun s => F (e, s)) t hk'
    have haf : aff p.2 b (F (e, t)) = Fk (e, t) := by simp only [hF, aff_back p.2 hb.ne']
    rw [hback, haf, (hcl e t hq.2).2.1, eq_comm, smul_eq_zero] at this
    exact this.resolve_left hb.ne'
  have hF0 : ∀ e, F (e, 0) = β e := fun e => by
    simp only [hF, hFk0, hβt, back_aff p.2 hb.ne']
  have hF1 : ∀ e, F (e, 1) = α e := fun e => by
    simp only [hF, hFk, (hWp e).2.1, hαt, back_aff p.2 hb.ne']
  have hFγ : EqOn (fun t => F (0, t)) γc (Icc 0 1) := by
    intro t ht
    have := hcw1 ht
    simp only [hc] at this
    simp only [hF, hFk, hβt0, hW0, ← this, back_aff p.2 hb.ne']
  have hFsd : ∀ t, DifferentiableAt ℝ (fun t => F (0, t)) t := fun t =>
    (hFd _).comp t ((differentiableAt_const _).prodMk differentiableAt_id)
  have hderiv : ∀ t ∈ Icc (0 : ℝ) 1, deriv (fun t => F (0, t)) t = deriv γc t := fun t ht =>
    deriv_eq_of_eqOn_Icc ht (hFsd t) ((hγc t ht).1.differentiableAt (by norm_num)) hFγ
  have hpt : ∀ t ∈ Icc (0 : ℝ) 1, pt F (0, t) = deriv γc t := fun t ht => by
    rw [pt_slice (hFd _), hderiv t ht]
  -- the germ along the endpoint curves
  have hσC : Continuous (fun e => (α e, β e)) := hαC.continuous.prodMk hβC.continuous
  have hσ0 : (α 0, β 0) = p := by
    simp only [hα, hβ, bendW_zero, hxdef]
  have hev : ∀ᶠ e in 𝓝 (0 : ℝ), C.ell m s (α e, β e) = (a * b)⁻¹ *
      dB k (aff p.2 b (α e, β e).1, aff p.2 b (α e, β e).2) := by
    have ht := hσC.tendsto 0
    rw [hσ0] at ht
    exact ht.eventually hgerm
  obtain ⟨ε, hε, hεp⟩ := Metric.eventually_nhds_iff.mp hev
  have hbox : ∀ e ∈ Ioo (-ε) ε, ∀ t ∈ Icc (0 : ℝ) 1, (e, t) ∈ Nset := fun e _ t ht =>
    ⟨trivial, by linarith [ht.1], by linarith [ht.2]⟩
  have hSf : ∀ e, Real.sqrt (Sf h F (e, 0)) = (a * b)⁻¹ * gNorm k (βt e) (δ • W e) := by
    intro e
    have h1 : pt F (e, 0) = b⁻¹ • (δ • W e) := by
      rw [pt_slice (hFd _)]
      simp only [hF]
      rw [deriv_back p.2 b (fun t => Fk (e, t))]
      simp only [(hFkd e).deriv]
    simp only [Sf, h1, hF0]
    exact sqrt_gIn_rescale ha hb hr (β e) (δ • W e)
  have hf : ∀ e ∈ Ioo (-ε) ε, C.ell m s (α e, β e) = Real.sqrt (Sf h F (e, 0)) := by
    intro e he
    have hd : dist e 0 < ε := by
      rw [Real.dist_eq, sub_zero, abs_lt]; exact ⟨he.1, he.2⟩
    rw [hεp hd, hSf, dB_comm]
    congr 1
    exact (hWp e).2.2.1
  have hSfℓ : Real.sqrt (Sf h F (0, 0)) = ℓ := by
    rw [← hf 0 ⟨by linarith, hε⟩, hσ0]
  have hSpos : 0 < Sf h F (0, 0) := Real.sqrt_pos.mp (hSfℓ ▸ hℓpos)
  have hSeq : Sf h F (0, 0) = ℓ ^ 2 := by rw [← hSfℓ, Real.sq_sqrt hSpos.le]
  -- smoothness of `ell`
  have hℓC : ContDiffAt ℝ 2 (C.ell m s) p := by
    have hA : ContDiff ℝ ∞ (fun q : P n => (aff p.2 b q.1, aff p.2 b q.2)) :=
      ((contDiff_fst.sub contDiff_const).const_smul b).prodMk
        ((contDiff_snd.sub contDiff_const).const_smul b)
    have hBG' : ContDiffAt ℝ ∞ (dB k) (aff p.2 b p.1, aff p.2 b p.2) := by
      rw [aff_self]; exact hBG
    have := (contDiffAt_const (c := (a * b)⁻¹)).mul (hBG'.comp p hA.contDiffAt)
    exact (this.of_le (by simp)).congr_of_eventuallyEq hgerm
  -- the curvature hypothesis
  have hβy1 : 1 ≤ C.β m s p.2 := by
    have h1 := scale_big C hC hm1 hs hyY
    have h2 := K0_pos C hC
    have hL : 0 < Real.sqrt (Lg n K) := Real.sqrt_pos.mpr (by linarith [one_le_Lg' (n := n) K])
    have : K 0 + 1 ≤ C.β m s p.2 := by
      by_contra hcon
      push Not at hcon
      have := mul_lt_mul_of_pos_left hcon hL
      linarith
    linarith
  set κ := c₁ * (a ^ 2 * C.β m s p.2) with hκ
  have hcurv : ∀ t ∈ Icc (0 : ℝ) 1, ∀ W' : E n, gIn h (F (0, t)) W' (pt F (0, t)) = 0 →
      gIn h (F (0, t)) (riem h (F (0, t)) W' (pt F (0, t)) (pt F (0, t))) W' ≤
        -(κ * Sf h F (0, 0)) * gIn h (F (0, t)) W' W' := by
    intro t ht W' horth
    have hFt : F (0, t) = γc t := hFγ ht
    rw [hFt, hpt t ht] at horth ⊢
    have hct : c t ∈ ball (0 : E n) 1 :=
      mem_ball_zero_iff.mpr (lt_of_le_of_lt (hcb t ht) (by linarith))
    have hz := scale_point_band C hC hm1 hs hyY hct
    have hzeq : p.2 + (Real.sqrt (Lg n K) * C.β m s p.2)⁻¹ • c t = γc t :=
      back_aff p.2 hb.ne' (γc t)
    rw [hzeq] at hz
    obtain ⟨hzΩ, hzt, -, hra, hβz⟩ := hz
    have hrz : 0 < C.r m s (γc t) := by
      have : 0 < Real.exp 2 * C.r m s (γc t) := lt_of_lt_of_le ha hra
      exact pos_of_mul_pos_right this (Real.exp_pos 2).le
    have horth' : gIn C.g (γc t) W' (deriv γc t) = 0 := by
      rw [gIn_h_eq] at horth
      rcases mul_eq_zero.mp horth with h0 | h0
      · exact absurd h0 (inv_ne_zero (pow_ne_zero 2 hrz.ne'))
      · exact h0
    have hK := hcK (γc t) ⟨hzΩ, hzt⟩ W' (deriv γc t) horth'
    rw [hconst t ht, hS0ℓ] at hK
    rw [hSeq]
    have hP : 0 ≤ gIn h (γc t) W' W' := h_nonneg C m hs0 (hγΩ t ht) W'
    have hβy0 : 0 ≤ C.β m s p.2 := by linarith
    have hκle : κ ≤ cK * (C.r m s (γc t) ^ 2 * C.β m s (γc t)) := by
      have e1 : a ^ 2 ≤ Real.exp 2 ^ 2 * C.r m s (γc t) ^ 2 := by
        rw [← mul_pow]; exact pow_le_pow_left₀ ha.le hra 2
      have e2 : C.β m s p.2 ≤ 3 / 2 * C.β m s (γc t) := by linarith
      calc κ = c₁ * (a ^ 2 * C.β m s p.2) := rfl
        _ ≤ c₁ * ((Real.exp 2 ^ 2 * C.r m s (γc t) ^ 2) * (3 / 2 * C.β m s (γc t))) := by
          gcongr
        _ = (c₁ * Real.exp 2 ^ 2 * 3) / 2 * (C.r m s (γc t) ^ 2 * C.β m s (γc t)) := by ring
        _ ≤ (2 * cK) / 2 * (C.r m s (γc t) ^ 2 * C.β m s (γc t)) := by
          gcongr
          have : 0 ≤ C.β m s (γc t) := by linarith
          positivity
        _ = cK * (C.r m s (γc t) ^ 2 * C.β m s (γc t)) := by ring
    have hℓ2 : 0 ≤ ℓ ^ 2 := sq_nonneg ℓ
    calc _ ≤ -(cK * (C.r m s (γc t) ^ 2 * C.β m s (γc t))) * ℓ ^ 2 * gIn h (γc t) W' W' := hK
      _ ≤ -(κ * ℓ ^ 2) * gIn h (γc t) W' W' := by
        have := mul_le_mul_of_nonneg_right hκle (mul_nonneg hℓ2 hP)
        have e1 : -(cK * (C.r m s (γc t) ^ 2 * C.β m s (γc t))) * ℓ ^ 2 * gIn h (γc t) W' W' =
            -(cK * (C.r m s (γc t) ^ 2 * C.β m s (γc t)) * (ℓ ^ 2 * gIn h (γc t) W' W')) := by ring
        have e2 : -(κ * ℓ ^ 2) * gIn h (γc t) W' W' = -(κ * (ℓ ^ 2 * gIn h (γc t) W' W')) := by
          ring
        rw [e1, e2]
        exact neg_le_neg this
  -- `0 ≤ κ ℓ² ≤ 1`
  have hμ0 : 0 ≤ κ * Sf h F (0, 0) := by
    rw [hSeq]; have : 0 ≤ C.β m s p.2 := by linarith
    positivity
  have hμ1 : κ * Sf h F (0, 0) ≤ 1 := by
    rw [hSeq, hκ]
    have hab : a * b * ℓ = dB k (ξ0, 0) := by
      rw [hℓ, ← mul_assoc, mul_inv_cancel₀ (mul_pos ha hb).ne', one_mul]
    have hb2 : C.β m s p.2 ≤ b ^ 2 := by
      have hL := one_le_Lg' (n := n) K
      have : b ^ 2 = Lg n K * C.β m s p.2 ^ 2 := by
        rw [hbdef, bS, mul_pow, Real.sq_sqrt (by linarith)]
      rw [this]
      calc C.β m s p.2 = 1 * C.β m s p.2 := by ring
        _ ≤ C.β m s p.2 * C.β m s p.2 := mul_le_mul_of_nonneg_right hβy1 (by linarith)
        _ = 1 * C.β m s p.2 ^ 2 := by ring
        _ ≤ Lg n K * C.β m s p.2 ^ 2 := mul_le_mul_of_nonneg_right hL (sq_nonneg _)
    have hξsq : 4 * Λ * ‖ξ0‖ ^ 2 ≤ 1 := by
      have e : 4 * Λ * ‖ξ0‖ ^ 2 = (8 * Λ * ‖ξ0‖) * (‖ξ0‖ / 2) := by ring
      rw [e]
      calc _ ≤ 1 * (‖ξ0‖ / 2) := mul_le_mul_of_nonneg_right hξ1.le (by positivity)
        _ ≤ 1 := by linarith
    have h1 : a ^ 2 * C.β m s p.2 * ℓ ^ 2 ≤ (a * b * ℓ) ^ 2 := by
      have : 0 ≤ a ^ 2 * ℓ ^ 2 := by positivity
      calc a ^ 2 * C.β m s p.2 * ℓ ^ 2 = (a ^ 2 * ℓ ^ 2) * C.β m s p.2 := by ring
        _ ≤ (a ^ 2 * ℓ ^ 2) * b ^ 2 := mul_le_mul_of_nonneg_left hb2 this
        _ = (a * b * ℓ) ^ 2 := by ring
    rw [hab] at h1
    have h2 : a ^ 2 * C.β m s p.2 * ℓ ^ 2 ≤ 1 := by linarith
    have h3 : 0 ≤ a ^ 2 * C.β m s p.2 * ℓ ^ 2 := by
      have : 0 ≤ C.β m s p.2 := by linarith
      positivity
    calc c₁ * (a ^ 2 * C.β m s p.2) * ℓ ^ 2 = c₁ * (a ^ 2 * C.β m s p.2 * ℓ ^ 2) := by ring
      _ ≤ 1 * (a ^ 2 * C.β m s p.2 * ℓ ^ 2) := mul_le_mul_of_nonneg_right hc₁1 h3
      _ ≤ 1 := by linarith
  -- positivity of the metric at `y`
  have hpd : ∀ v : E n, gIn h p.2 v v = 0 → v = 0 := by
    intro v hv
    by_contra hne
    have hw : (fun i => v i) ≠ 0 := fun h0 => hne (by ext i; exact congrFun h0 i)
    have hpos := PG.gInner_pos (D1.posDef_g C hyΩ) hw
    rw [gIn_h_eq] at hv
    have : gIn C.g p.2 v v = 0 := by
      rcases mul_eq_zero.mp hv with h0 | h0
      · exact absurd h0 (inv_ne_zero (pow_ne_zero 2 ha.ne'))
      · exact h0
    exact absurd this hpos.ne'
  -- the parallel field
  have hZd : ∀ t ∈ Icc (0 : ℝ) 1, DifferentiableAt ℝ Z t := fun t ht =>
    (hZ t ht).1.differentiableAt one_ne_zero
  have hZp : ∀ t ∈ Icc (0 : ℝ) 1, cd h (fun t => F (0, t)) Z t = 0 := by
    intro t ht
    unfold cd
    rw [hderiv t ht, hFγ ht]
    exact (hZ t ht).2
  have hcOK : CurveOK h (fun t => F (0, t)) :=
    h_curveOK C m hs0 (fun t _ => (hFC.comp (contDiff_const.prodMk contDiff_id)).contDiffAt.of_le
      (by simp)) (fun t ht => hFΩ (0, t) (hbox 0 ⟨by linarith, hε⟩ t ht))
  -- the abstract estimate
  have hmain := index_of_family hGF hε hbox hcOK hℓC hαC hβC hF1 hF0
    (by simp only [hα, bendW_zero, hxdef]) (by simp only [hβ, bendW_zero])
    (bendW_deriv0 hη0.ne' x U Γx) (bendW_deriv0 hη0.ne' p.2 V Γy)
    (bendW_deriv2 hη0.ne' x U Γx) (bendW_deriv2 hη0.ne' p.2 V Γy) hf hSpos hcurv hμ0 hμ1 hpd
    hZd hZp hZ1
  -- translation
  have hX0 : pt F (0, 0) = deriv γc 0 := hpt 0 hI0
  have hSy : Sf h F (0, 0) = gIn h p.2 (deriv γc 0) (deriv γc 0) := by
    simp only [Sf, hX0]
    rw [show F (0, 0) = p.2 by rw [hF0, hβ, bendW_zero]]
  have hSpos' : 0 < gIn h p.2 (deriv γc 0) (deriv γc 0) := hSy ▸ hSpos
  have hUp : Up = Z 0 - (gIn h p.2 (Z 0) (pt F (0, 0)) / Sf h F (0, 0)) • pt F (0, 0) := by
    simp only [Up, T, hX0, hSy]
    rw [gIn_proj h p.2 (Z 0) (deriv γc 0) hSpos']
  have hVp : Vp = V - (gIn h p.2 V (pt F (0, 0)) / Sf h F (0, 0)) • pt F (0, 0) := by
    simp only [Vp, T, hX0, hSy]
    rw [gIn_proj h p.2 V (deriv γc 0) hSpos']
  rw [← hUp, ← hVp, hSeq, hκ] at hmain
  have hA0 : 0 ≤ gIn h p.2 (Up - Vp) (Up - Vp) := h_nonneg C m hs0 hyΩ _
  have hB0 : 0 ≤ gIn h p.2 Up Up + gIn h p.2 Vp Vp :=
    add_nonneg (h_nonneg C m hs0 hyΩ _) (h_nonneg C m hs0 hyΩ _)
  have hβ0 : 0 ≤ C.β m s p.2 := by linarith
  have hE : 0 ≤ ℓ ^ 2 * a ^ 2 * C.β m s p.2 * (gIn h p.2 Up Up + gIn h p.2 Vp Vp) := by
    positivity
  show c₁ / 8 * (gIn h p.2 (Up - Vp) (Up - Vp) +
      ℓ ^ 2 * a ^ 2 * C.β m s p.2 * (gIn h p.2 Up Up + gIn h p.2 Vp Vp)) ≤
    ℓ * prodHess h h (C.ell m s) p U V
  linarith [mul_le_mul_of_nonneg_right hc₁1 hA0]

end LocalCalderon.Thm21.Geom.Idx
