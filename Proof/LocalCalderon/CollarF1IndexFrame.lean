module

public import Proof.LocalCalderon.CollarF1ProductTangential
import Proof.LocalCalderon.CollarD5IndexGap
import Proof.LocalCalderon.CollarD4Expansions
import Mathlib

/-! The full transverse index estimate in the parallel frame used by the
tangential energy multiplier. The minimizing frame is the one from D5. -/

@[expose] public section
noncomputable section
namespace LocalCalderon.Thm21.Geom.Energy
open Set Filter
open scoped ContDiff Topology
open LocalCalderon.Thm21 D4X D4Local Idx Idx.GeoFam
variable {n : ℕ}

def perp (h : MetricField n) (y T U : E n) : E n := U - gIn h y U T • T

theorem index_parallel_frame (K : ℕ → ℝ) :
    ∃ c₀ > (0 : ℝ), ∃ m₀ : ℕ, ∀ m ≥ m₀, ∀ s ∈ Ioc (0 : ℝ) 1,
      ∀ C : Collar n, C.Bounded K → ∀ p ∈ C.Near m s,
      let h := C.h m s 0
      let L := C.ell m s p
      let Eₓ := WithLp.toLp 2 (dxGrad h (C.ell m s) p)
      let T := -WithLp.toLp 2 (dyGrad h (C.ell m s) p)
      let η₂ := L ^ 2 * C.r m s p.2 ^ 2 * C.β m s p.2
      gIn h p.2 T T = 1 ∧ ∀ U V : E n, ∃ Q : E n,
        gIn h p.2 Q Q = gIn h p.1 U U ∧ gIn h p.2 Q T = gIn h p.1 U Eₓ ∧
        let a := perp h p.2 T Q
        let b := perp h p.2 T V
        c₀ * (gIn h p.2 (a - b) (a - b) + η₂ *
          (gIn h p.2 a a + gIn h p.2 b b)) ≤ L * prodHess h h (C.ell m s) p U V := by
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
  obtain ⟨hea, heb⟩ := endpoint_gradient_alignment hc hL rfl hspeed (hpd _ hxΩ)
    (hpd _ hyΩ) hdx hdy hex hey
  let Eₓ := WithLp.toLp 2 (dxGrad h (C.ell m s) p)
  let T := -WithLp.toLp 2 (dyGrad h (C.ell m s) p)
  have hv1 : deriv c 1 = L • Eₓ := by
    ext i
    exact congrFun hea i
  have hv0 : deriv c 0 = L • T := by
    ext i
    change (deriv c 0) i = L * -(dyGrad h (C.ell m s) p i)
    have hh := congrFun heb i
    change (deriv c 0) i = (-L) * dyGrad h (C.ell m s) p i at hh
    rw [hh, neg_mul, mul_neg]
  have hT : (gNorm h p.2 (deriv c 0))⁻¹ • deriv c 0 = T := by
    have hsp := hspeed 0 ⟨le_rfl, zero_le_one⟩
    rw [hc.2.1] at hsp
    rw [hsp, hv0, smul_smul, inv_mul_cancel₀ hL.ne', one_smul]
  constructor
  · let Eᵧ := WithLp.toLp 2 (dyGrad h (C.ell m s) p)
    have hEy : gIn h p.2 Eᵧ Eᵧ = 1 := hey
    change gIn h p.2 (-Eᵧ) (-Eᵧ) = 1
    rw [← neg_one_smul ℝ Eᵧ, D1.cc_gIn_smul_left, D1.cc_gIn_smul_right, hEy]
    norm_num
  · intro U V
    obtain ⟨Z, hPar, hZ1⟩ := hpar U
    have hok := h_curveOK C m hs.1 hgeoc hΩ
    have hZd (t) (ht : t ∈ Icc (0 : ℝ) 1) : DifferentiableAt ℝ Z t :=
      (hPar t ht).1.differentiableAt one_ne_zero
    have hcd (t) (ht : t ∈ Icc (0 : ℝ) 1) : DifferentiableAt ℝ (deriv c) t := by
      have H := (hgeo t ht).1.fderiv_right (m := 1) (by norm_num)
      exact (H.clm_apply contDiffAt_const).differentiableAt one_ne_zero
    have hZZ := hok.par_gIn_const hZd hZd (fun t ht => (hPar t ht).2)
      (fun t ht => (hPar t ht).2) (t := 1) ⟨zero_le_one, le_rfl⟩
    have hZT := hok.par_gIn_const hZd hcd (fun t ht => (hPar t ht).2)
      (fun t ht => (hgeo t ht).2) (t := 1) ⟨zero_le_one, le_rfl⟩
    rw [hc.2.1, hc.2.2.1, hZ1] at hZZ hZT
    rw [hv1, hv0, D1.cc_gIn_smul_right, D1.cc_gIn_smul_right] at hZT
    have hq := hidx m (by omega) s hs C hC p hp c hgeo hc.2.1 hc.2.2.1 hΩ hlen U V Z hPar hZ1
    dsimp only at hq
    rw [hT] at hq
    exact ⟨Z 0, hZZ.symm, (mul_left_cancel₀ hL.ne' hZT).symm, hq⟩

end LocalCalderon.Thm21.Geom.Energy
