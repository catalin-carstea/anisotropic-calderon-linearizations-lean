module

public import Proof.LocalCalderon.CollarD5Tangent
public import Proof.LocalCalderon.CollarD4Index
import Proof.LocalCalderon.CollarD4Expansions
import Mathlib

/-! Positivity of the product Hessian of the rescaled distance. -/

@[expose] public section
noncomputable section
namespace LocalCalderon.Thm21.Geom
open Set Filter
open scoped ContDiff Topology
open LocalCalderon.Thm21 D4X D4Local Idx Idx.GeoFam
variable {n : ℕ}

/-- The rescaled distance is smooth near the short off-diagonal pairs. -/
theorem ell_contDiffAt_near (K : ℕ → ℝ) :
    ∃ m₀ : ℕ, ∀ m ≥ m₀, ∀ s ∈ Ioc (0 : ℝ) 1, ∀ (C : Collar n),
      C.Bounded K → ∀ p ∈ C.Near m s, ContDiffAt ℝ ∞ (C.ell m s) p := by
  obtain ⟨Λ, B, ρ, Cj, m₀, _, _, _, hpack⟩ := near_pack (n := n) K
  refine ⟨m₀, fun m hm s hs C hC p hp => ?_⟩
  obtain ⟨_, _, _, _, hbg, _, hgerm⟩ := hpack m hm s hs C hC p hp
  let k := kS K C m s p.2
  let z : P n → P n := fun q =>
    (aff p.2 (bS K C m s p.2) q.1, aff p.2 (bS K C m s p.2) q.2)
  have haff : ContDiff ℝ ∞ z := by
    dsimp [z]
    unfold aff
    fun_prop
  have hd : ContDiffAt ℝ ∞ (dB k) (z p) := by
    simpa only [z, aff_self] using hbg.1
  have h : ContDiffAt ℝ ∞ (dB k ∘ z) p := hd.comp p haff.contDiffAt
  exact (contDiffAt_const.mul h).congr_of_eventuallyEq hgerm

/-- The index estimate implies a positive gap when the first endpoint
direction is tangent to the distance sphere. No orthogonality hypothesis
on the second endpoint is needed for this lower bound. -/
theorem index_tangential_gap (K : ℕ → ℝ) :
    ∃ c₀ > (0 : ℝ), ∃ m₀ : ℕ, ∀ m ≥ m₀, ∀ s ∈ Ioc (0 : ℝ) 1,
      ∀ C : Collar n, C.Bounded K → ∀ p ∈ C.Near m s,
      let h := C.h m s 0
      let e := WithLp.toLp 2 (gradVec h (fun x => C.ell m s (x, p.2)) p.1)
      (∀ U V, 0 ≤ prodHess h h (C.ell m s) p U V) ∧
      ∀ U V, gIn h p.1 U e = 0 →
        c₀ * C.ell m s p * C.r m s p.2 ^ 2 * C.β m s p.2 * gIn h p.1 U U ≤
          prodHess h h (C.ell m s) p U V := by
  obtain ⟨mi, hmin⟩ := exists_minimizing_adm_near (n := n) K
  obtain ⟨c₀, hc₀, mb, hidx⟩ := index_bound (n := n) K
  obtain ⟨_, me, hends⟩ := ends (n := n) K
  obtain ⟨mp, hdiff⟩ := ell_contDiffAt_near (n := n) K
  refine ⟨c₀, hc₀, 1 + mi + mb + me + mp, fun m hm s hs C hC p hp => ?_⟩
  let h := C.h m s 0
  let L := C.ell m s p
  obtain ⟨c, hc, hgeo, hlen, hL, hpar⟩ := hmin m (by omega) s hs C hC p hp
  have hgeoc t ht : ContDiffAt ℝ 2 c t := (hgeo t ht).1
  have hΩ : ∀ t ∈ Icc (0 : ℝ) 1, c t ∈ C.Ωc := hc.2.2.2
  have hvel := (geod_speed C m hs.1 hgeo hΩ).1
  have hlen0 := (geod_speed C m hs.1 hgeo hΩ).2
  have hspeed (t : ℝ) (ht : t ∈ Icc 0 1) : gNorm h (c t) (deriv c t) = L := by
    change Real.sqrt (gIn h (c t) (deriv c t) (deriv c t)) = _
    rw [hvel t ht, ← hlen0]
    exact hlen
  have hxΩ : p.1 ∈ C.Ωc := hc.2.2.1 ▸ hΩ 1 ⟨zero_le_one, le_rfl⟩
  have hyΩ : p.2 ∈ C.Ωc := hc.2.1 ▸ hΩ 0 ⟨le_rfl, zero_le_one⟩
  have hpd (z : E n) (hz : z ∈ C.Ωc) : (h z).PosDef := by
    change (((C.r m s z ^ 2)⁻¹) • C.gam 0 z).PosDef
    exact (D1.cc_gam_posDef C 0 (C.Ωc_sub hz)).smul (inv_pos.mpr (pow_pos (D1.cc_r_pos C m hs.1 z) 2))
  have hsm := hdiff m (by omega) s hs C hC p hp
  have hdell : DifferentiableAt ℝ (C.ell m s) p := hsm.differentiableAt (by simp)
  let zx : E n → P n := fun x => (x, p.2)
  let zy : E n → P n := fun y => (p.1, y)
  have hzx : DifferentiableAt ℝ zx p.1 := differentiableAt_id.prodMk (differentiableAt_const _)
  have hzy : DifferentiableAt ℝ zy p.2 := (differentiableAt_const _).prodMk differentiableAt_id
  have Hx : DifferentiableAt ℝ ((C.ell m s) ∘ zx) p.1 := hdell.comp p.1 hzx
  have Hy : DifferentiableAt ℝ ((C.ell m s) ∘ zy) p.2 := hdell.comp p.2 hzy
  have hdx : DifferentiableAt ℝ (fun x => C.ell m s (x, p.2)) p.1 := Hx
  have hdy : DifferentiableAt ℝ (fun y => C.ell m s (p.1, y)) p.2 := Hy
  obtain ⟨_, ⟨hex, _, _⟩, ⟨hey, _, _⟩⟩ := hends m (by omega) s hs C hC p hp
  obtain ⟨hea, -⟩ := endpoint_gradient_alignment hc hL rfl hspeed (hpd _ hxΩ)
    (hpd _ hyΩ) hdx hdy hex hey
  have hv1 : deriv c 1 = L • WithLp.toLp 2 (gradVec h (fun x => C.ell m s (x,p.2)) p.1) := by
    ext i
    exact congrFun hea i
  have hβ : 0 < C.β m s p.2 := D4Local.beta_pos_Y C (by omega) hs hp.1
  have hcoeff : 0 ≤ L ^ 2 * C.r m s p.2 ^ 2 * C.β m s p.2 := by positivity
  have hcoeff' : 0 ≤ c₀ * (L ^ 2 * C.r m s p.2 ^ 2 * C.β m s p.2) := by positivity
  let T := (gNorm h p.2 (deriv c 0))⁻¹ • deriv c 0
  have hZ (U V : E n) : ∃ Z : ℝ → E n, IsPar h c Z ∧ Z 1 = U ∧
      let u := Z 0 - gIn h p.2 (Z 0) T • T
      let v := V - gIn h p.2 V T • T
      c₀ * (gIn h p.2 (u - v) (u - v) +
             L ^ 2 * C.r m s p.2 ^ 2 * C.β m s p.2 * (gIn h p.2 u u + gIn h p.2 v v)) ≤
        L * prodHess h h (C.ell m s) p U V := by
    obtain ⟨Z, hZ, hZ1⟩ := hpar U
    exact ⟨Z, hZ, hZ1, hidx m (by omega) s hs C hC p hp c hgeo hc.2.1 hc.2.2.1
      hΩ hlen U V Z hZ hZ1⟩
  have hn := h_nonneg C m hs.1 hyΩ
  constructor
  · intro U V
    obtain ⟨Z, _, _, h⟩ := hZ U V
    dsimp only at h
    exact nonneg_of_mul_nonneg_right
      (le_trans (mul_nonneg hc₀.le (add_nonneg (hn _) (mul_nonneg hcoeff (add_nonneg (hn _) (hn _))))) h) hL
  · intro U V htU
    obtain ⟨Z, hPar, hZ1, hb⟩ := hZ U V
    let v := V - gIn h p.2 V T • T
    have hok := h_curveOK C m hs.1 hgeoc hΩ
    have hZd (t) (ht : t ∈ Icc (0 : ℝ) 1) : DifferentiableAt ℝ Z t :=
      (hPar t ht).1.differentiableAt one_ne_zero
    have hcd (t) (ht : t ∈ Icc (0 : ℝ) 1) : DifferentiableAt ℝ (deriv c) t := by
      have H := (hgeo t ht).1.fderiv_right (m := 1) (by norm_num)
      exact (H.clm_apply contDiffAt_const).differentiableAt one_ne_zero
    have hZ0 : gIn h p.2 (Z 0) T = 0 := by
      have H := hok.par_gIn_const hZd hcd (fun t ht => (hPar t ht).2) (fun t ht => (hgeo t ht).2)
        (t := 1) ⟨zero_le_one, le_rfl⟩
      rw [hc.2.1, hc.2.2.1, hZ1, hv1, D1.cc_gIn_smul_right, htU, mul_zero] at H
      have h0 : gIn h p.2 (Z 0) (deriv c 0) = 0 := H.symm
      simp [T, D1.cc_gIn_smul_right, h0]
    have hZZ := hok.par_gIn_const hZd hZd (fun t ht => (hPar t ht).2) (fun t ht => (hPar t ht).2)
      (t := 1) ⟨zero_le_one, le_rfl⟩
    rw [hc.2.1, hc.2.2.1, hZ1] at hZZ
    dsimp only at hb
    rw [hZ0, zero_smul, sub_zero, ← hZZ] at hb
    apply le_of_mul_le_mul_left _ hL
    calc L * (c₀ * L * C.r m s p.2 ^ 2 * C.β m s p.2 * gIn h p.1 U U) =
        c₀ * (L ^ 2 * C.r m s p.2 ^ 2 * C.β m s p.2 * gIn h p.1 U U) := by ring
      _ ≤ L * prodHess h h (C.ell m s) p U V := by
        have huv := hn (Z 0 - v)
        have hv := hn v
        change c₀ * (gIn h p.2 (Z 0 - v) (Z 0 - v) +
          L ^ 2 * C.r m s p.2 ^ 2 * C.β m s p.2 *
            (gIn h p.1 U U + gIn h p.2 v v)) ≤ L * prodHess h h (C.ell m s) p U V at hb
        nlinarith only [hb, mul_nonneg hc₀.le huv, mul_nonneg hcoeff' hv]

end LocalCalderon.Thm21.Geom
