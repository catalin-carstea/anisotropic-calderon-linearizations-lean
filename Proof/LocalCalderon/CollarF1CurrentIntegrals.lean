module

public import Proof.LocalCalderon.CollarF1RadialProduct
public import Proof.LocalCalderon.CollarF1TangentialCurrent
import Proof.LocalCalderon.CollarF1CurrentTest
import Proof.LocalCalderon.CollarD5Dual
import Mathlib

@[expose] public section
noncomputable section
namespace LocalCalderon.Thm21.Geom.Energy

open LocalCalderon.Thm21 Set Filter MeasureTheory
open scoped ContDiff Topology
variable {n : ℕ}

def tangentDivergence (C : Collar n) (m : ℕ) (s : ℝ) (u : P n → ℝ) (p : P n) : ℝ :=
  coordDiv (tangentCurrent (C.h m s 0) (C.h m s 1) ((n : ℝ) - 1 / 2) (C.ell m s) u)
    (PU.pe n p)

def radialDivergence (C : Collar n) (m : ℕ) (s : ℝ) (u : P n → ℝ) (p : P n) : ℝ :=
  coordDiv (collarLeftCurrent C m s (radialProductLeft C m s u)) (PU.pe n p)

def hardyDivergence (C : Collar n) (m : ℕ) (s : ℝ) (u : P n → ℝ) (p : P n) : ℝ :=
  coordDiv (collarLeftCurrent C m s (hardyProductLeft C m s u)) (PU.pe n p)

private theorem notMem_tsupport_pullback {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {F : Y → ℝ} {f : X → Y} {x : X} (hf : ContinuousAt f x) (hx : f x ∉ tsupport F) :
    x ∉ tsupport (F ∘ f) :=
  notMem_tsupport_iff_eventuallyEq.mpr
    (hf.tendsto.eventually (notMem_tsupport_iff_eventuallyEq.mp hx))

private theorem tangentCurrent_zero (C : Collar n) (m : ℕ) (s : ℝ) (u : P n → ℝ)
    {q : E (n+n)} (hq : (PU.pe n).symm q ∉ tsupport u) :
    tangentCurrent (C.h m s 0) (C.h m s 1) ((n : ℝ) - 1/2) (C.ell m s) u q = 0 := by
  have hq' := notMem_tsupport_pullback (PU.pe n).symm.continuous.continuousAt hq
  ext i
  simp [tangentCurrent, rellichCurrent_zero_off hq']

private theorem radialCurrent_zero (C : Collar n) (m : ℕ) (s : ℝ) (u : P n → ℝ)
    {q : E (n+n)} (hq : (PU.pe n).symm q ∉ tsupport u) :
    collarLeftCurrent C m s (radialProductLeft C m s u) q = 0 := by
  let p := (PU.pe n).symm q
  have hp : p.1 ∉ tsupport (fun x => u (x,p.2)) :=
    notMem_tsupport_pullback ((continuous_id.prodMk continuous_const).continuousAt (x := p.1))
      (show (p.1,p.2) ∉ tsupport u from hq)
  ext i
  obtain ⟨j, rfl⟩ := finSumFinEquiv.surjective i
  rcases j with j | j
  · simp only [collarLeftCurrent, blockField, Equiv.symm_apply_apply, Sum.elim_inl]
    simp [radialProductLeft, radialCurrentCore, p, rellichCurrent_zero_off hp]
  · simp only [collarLeftCurrent, blockField, Equiv.symm_apply_apply, Sum.elim_inr, mul_zero,
      Pi.zero_apply]

private theorem hardyCurrent_zero (C : Collar n) (m : ℕ) (s : ℝ) (u : P n → ℝ)
    {q : E (n+n)} (hq : (PU.pe n).symm q ∉ tsupport u) :
    collarLeftCurrent C m s (hardyProductLeft C m s u) q = 0 := by
  have hu0 := image_eq_zero_of_notMem_tsupport hq
  ext i
  obtain ⟨j, rfl⟩ := finSumFinEquiv.surjective i
  rcases j with j | j
  · simp only [collarLeftCurrent, blockField, Equiv.symm_apply_apply, Sum.elim_inl]
    simp [hardyProductLeft, hu0]
  · simp only [collarLeftCurrent, blockField, Equiv.symm_apply_apply, Sum.elim_inr, mul_zero,
      Pi.zero_apply]

theorem principal_divergence_integrals (K : ℕ → ℝ) (hn : 2 ≤ n) :
    ∃ m₀ : ℕ, ∀ m ≥ m₀, ∀ s ∈ Ioc (0 : ℝ) 1, ∀ C : Collar n, C.Bounded K →
      ∀ u : P n → ℝ, ContDiff ℝ 2 u → HasCompactSupport u → tsupport u ⊆ energyOuter C m s →
      let S := C.Ωs m s
      let T := tangentDivergence C m s u
      let R := radialDivergence C m s u
      let H := hardyDivergence C m s u
      IntegrableOn T S ∧ IntegrableOn R S ∧ IntegrableOn H S ∧
      (∫ p in S, T p) ≤ 0 ∧ (∫ p in S, R p) = 0 ∧ (∫ p in S, H p) ≤ 0 := by
  obtain ⟨mG, hG⟩ := energy_domain_geometry (n := n) K hn
  obtain ⟨_, mE, hE⟩ := D4X.ends (n := n) K
  refine ⟨mG + mE + 1, fun m hm s hs C hC u hu huc hsu => ?_⟩
  dsimp only
  let U := energyIntegrationDomain C m s
  let h := C.h m s 0
  let g := C.h m s 1
  let l := C.ell m s
  let e := PU.pe n
  let k := (n : ℝ) - 1/2
  obtain ⟨hS, hSd, hGeom⟩ := hG m (by omega) s hs C hC
  have hGeom1 (p) (hp : p ∈ U) : (p ∈ C.Ωs m s ↔ 1 < l p) ∧ ContDiffAt ℝ 1 l p :=
    ⟨(hGeom p hp).1, (hGeom p hp).2.2.2.2.2.of_le (by simp)⟩
  have hEik (p) (hp : p ∈ U) :
      gInner h p.1 (dxGrad h l p) (dxGrad h l p) = 1 :=
    (hE m (by omega) s hs C hC p (hGeom p hp).2.1).2.1.1
  have ht (i) : ContDiffOn ℝ 1 (fun q => tangentCurrent h g k l u q i) (e.symm ⁻¹' U) := by
    intro q hq
    have hqq : e (e.symm q) = q := e.apply_symm_apply q
    obtain ⟨_, _, hx, hy, hL, hl⟩ := hGeom (e.symm q) hq
    have hh := tangentCurrent_contDiffAt C m hs.1 hx hy hL (hl.of_le (by simp)) hu.contDiffAt k i
    rw [show (PU.pe n) (e.symm q) = q from hqq] at hh
    exact hh.contDiffWithinAt
  have hRadialAt {p : P n} (hp : p ∈ U) (i) :
      ContDiffAt ℝ 1 (fun q => radialProductLeft C m s u q i) p := by
    obtain ⟨_, _, hx, hy, hL, hl⟩ := hGeom p hp
    exact radialProductLeft_contDiffAt C m hs.1 hx hy hL (hl.of_le (by simp)) hu.contDiffAt i
  have hr (i) : ContDiffOn ℝ 1 (fun q => collarLeftCurrent C m s (radialProductLeft C m s u) q i)
      (e.symm ⁻¹' U) := by
    intro q hq
    obtain ⟨_, _, hx, hy, _, _⟩ := hGeom (e.symm q) hq
    have hh := collarLeftCurrent_contDiffAt C m hs.1 hx hy (hRadialAt hq) i
    rw [show (PU.pe n) (e.symm q) = q from e.apply_symm_apply q] at hh
    exact hh.contDiffWithinAt
  have hhdy (i) : ContDiffOn ℝ 1 (fun q => collarLeftCurrent C m s (hardyProductLeft C m s u) q i)
      (e.symm ⁻¹' U) := by
    intro q hq
    obtain ⟨_, _, hx, hy, hL, hl⟩ := hGeom (e.symm q) hq
    have hh := collarLeftCurrent_contDiffAt C m hs.1 hx hy
      (hardyProductLeft_contDiffAt C m hs.1 hx hy hL (hl.of_le (by simp)) hu.contDiffAt) i
    rw [show (PU.pe n) (e.symm q) = q from e.apply_symm_apply q] at hh
    exact hh.contDiffWithinAt
  obtain ⟨htI, htFlux, _⟩ := collar_coordDiv_integral huc hsu hS hSd hGeom1 ht
    (fun _ hq => tangentCurrent_zero C m s u hq)
  obtain ⟨hrI, _, hrFlux⟩ := collar_coordDiv_integral huc hsu hS hSd hGeom1 hr
    (fun _ hq => radialCurrent_zero C m s u hq)
  obtain ⟨hhI, hhFlux, _⟩ := collar_coordDiv_integral huc hsu hS hSd hGeom1 hhdy
    (fun _ hq => hardyCurrent_zero C m s u hq)
  refine ⟨htI, hrI, hhI, htFlux ?_, ?_, hhFlux ?_⟩
  · intro q hq
    have hp : e.symm q ∈ U := hq
    obtain ⟨_, _, hx, hy, hL, hl⟩ := hGeom _ hp
    have hh := tangentCurrent_flux C m hs.1 hx hy hL (hl.differentiableAt (by simp))
      (hEik _ hp) u k
    rwa [show (PU.pe n) (e.symm q) = q from e.apply_symm_apply q] at hh
  · let a : ℝ → ℝ := fun r => r ^ k - 1
    let F := fun q =>
      let p := e.symm q
      dslope a 1 (l p) * (Jg (blockMetric h g) q * radialEnergyWeight C m s p.2 *
        coordDot (fun i => d1 (fun x => l (x,p.2)) i p.1) (radialCurrentCore h l u p))
    have hak : ContDiffOn ℝ 1 a (Ioi 0) := by
      intro z hz
      exact ((Real.contDiffAt_rpow_const_of_ne (p := k) (show 0 < z from hz).ne').sub
        contDiffAt_const).contDiffWithinAt
    have ha1 : DifferentiableAt ℝ a 1 :=
      ((hak 1 zero_lt_one).contDiffAt (Ioi_mem_nhds zero_lt_one)).differentiableAt one_ne_zero
    have htSlope : ContinuousOn (dslope a 1) (Ioi 0) :=
      (continuousOn_dslope (Ioi_mem_nhds zero_lt_one)).2 ⟨hak.continuousOn, ha1⟩
    have hcontL : ContinuousOn (l ∘ e.symm) (e.symm ⁻¹' U) := by
      intro q hq
      have hh := (hGeom (e.symm q) hq).2.2.2.2.2.continuousAt
      exact (hh.comp e.symm.continuous.continuousAt).continuousWithinAt
    apply hrFlux F
    · refine (htSlope.comp hcontL (fun q hq => (hGeom (e.symm q) hq).2.2.2.2.1)).mul ?_
      intro q hq
      obtain ⟨_, _, hx, hy, _, hl⟩ := hGeom (e.symm q) hq
      have hJ := (contDiffAt_collar_productDensity C m hs.1 hx hy).continuousAt
      rw [show (PU.pe n) (e.symm q) = q from e.apply_symm_apply q] at hJ
      have hys : ContinuousAt (fun z => (e.symm z).2) q :=
        continuous_snd.continuousAt.comp (e.symm.continuous.continuousAt (x := q))
      have ha' : ContinuousAt (fun z => radialEnergyWeight C m s (e.symm z).2) q :=
        ContinuousAt.comp (f := fun z => (e.symm z).2) (g := radialEnergyWeight C m s)
          (radialEnergyWeight_contDiffAt C m hs.1 hy).continuousAt hys
      have hF (i) : ContDiffAt ℝ 1 (fun p : P n => d1 (fun x => l (x,p.2)) i p.1) (e.symm q) := by
        have hd := ((hl.of_le (by simp : (2 : ℕ∞ω) ≤ ∞)).fderiv_right (m := 1) (by norm_num))
        have hd' : ContDiffAt ℝ 1 (fun p => PG.rx l p i) (e.symm q) :=
          hd.clm_apply contDiffAt_const
        apply hd'.congr_of_eventuallyEq
        filter_upwards [(hl.of_le (by simp : (2 : ℕ∞ω) ≤ ∞)).eventually (by simp)] with r hr'
        exact (rx_fderiv_slice (hr'.differentiableAt (by norm_num)) i).symm
      have hR (i) : ContDiffAt ℝ 1 (fun p => radialCurrentCore h l u p i) (e.symm q) :=
        radialCurrentCore_contDiffAt
          (fun i j => (collar_h_inv_entry C m hs.1 0 hx i j).of_le (by simp))
          (hl.of_le (by simp)) hu.contDiffAt i
      have hB : ContinuousAt (fun p : P n =>
          coordDot (fun i => d1 (fun x => l (x,p.2)) i p.1) (radialCurrentCore h l u p)) (e.symm q) := by
        unfold coordDot
        exact (ContDiffAt.sum fun i _ => (hF i).mul (hR i)).continuousAt
      exact ((hJ.mul ha').mul (hB.comp e.symm.continuous.continuousAt)).continuousWithinAt
    · intro q hq
      let p := e.symm q
      have hqeq : (PU.pe n) p = q := e.apply_symm_apply q
      obtain ⟨_, _, _, _, _, hl⟩ := hGeom p hq
      have hf := collarLeftCurrent_flux C m s (hl.differentiableAt (by simp)) (radialProductLeft C m s u)
      rw [hqeq] at hf
      rw [hf]
      have ha0 : a 1 = 0 := by simp [a]
      have he : a (l p) = (l p - 1) * dslope a 1 (l p) := by
        simpa only [smul_eq_mul, ha0, sub_zero] using (sub_smul_dslope a 1 (l p)).symm
      unfold F radialProductLeft
      change _ = (l p - 1) * _
      simp only [coordDot, mul_left_comm (d1 _ _ _), ← Finset.mul_sum]
      change _ * (radialEnergyWeight C m s p.2 * a (l p) * _) = _
      rw [he]
      ring
  · intro q hq
    let p := e.symm q
    have hqeq : (PU.pe n) p = q := e.apply_symm_apply q
    obtain ⟨_, hNear, hx, _, hL, hl⟩ := hGeom p hq
    have hf := collarLeftCurrent_flux C m s (hl.differentiableAt (by simp)) (hardyProductLeft C m s u)
    rw [hqeq] at hf
    rw [hf]
    have hβ := D4Local.beta_pos_Y C (m := m) (by omega) hs hNear.1
    have hρ : 0 ≤ Jg (blockMetric h g) q := Real.sqrt_nonneg _
    simp only [hardyProductLeft, coordDot, mul_left_comm (d1 _ _ _), ← Finset.mul_sum]
    change 0 ≤ Jg (blockMetric h g) q *
      (radialEnergyWeight C m s p.2 * u p ^ 2 * l p ^ ((n : ℝ) - 3/2) *
        coordDot (fun i => d1 (fun x => l (x,p.2)) i p.1) (gradVec h (fun x => l (x,p.2)) p.1))
    rw [cotangent_grad_eq_inner ((collar_h_smoothElliptic C m hs.1 0).2 _ hx)]
    change 0 ≤ _ * (_ * _ * _ * gInner h p.1 (dxGrad h l p) (dxGrad h l p))
    rw [hEik p hq]
    have ha : 0 ≤ radialEnergyWeight C m s p.2 := mul_nonneg (sq_nonneg _) hβ.le
    have hw : 0 ≤ l p ^ ((n : ℝ) - 3/2) := Real.rpow_nonneg hL.le _
    positivity

end LocalCalderon.Thm21.Geom.Energy
