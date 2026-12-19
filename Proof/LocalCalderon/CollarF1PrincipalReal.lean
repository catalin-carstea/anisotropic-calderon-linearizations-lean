module

public import Proof.LocalCalderon.CollarF1CurrentBulkBounds
import Proof.LocalCalderon.CollarF1BulkAssembly
import Proof.LocalCalderon.CollarD4XTrace
import Proof.LocalCalderon.CollarD4XEnd
import Proof.LocalCalderon.CollarD5Dual
import Proof.LocalCalderon.Thm21LeavesMag
import Proof.LocalCalderon.PropGermC4Bridge
import Mathlib

@[expose] public section
noncomputable section
namespace LocalCalderon.Thm21.Geom.Energy

open LocalCalderon.Thm21 Set Filter MeasureTheory
open scoped ContDiff Topology
variable {n : ℕ}

private theorem contDiff_rx {u : P n → ℝ} (hu : ContDiff ℝ ∞ u) (i : Fin n) :
    ContDiff ℝ ∞ (fun p => PG.rx u p i) :=
  (hu.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const

private theorem contDiff_ry {u : P n → ℝ} (hu : ContDiff ℝ ∞ u) (i : Fin n) :
    ContDiff ℝ ∞ (fun p => PG.ry u p i) :=
  (hu.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const

private theorem d2_real_slice_fst {u : P n → ℝ} (hu : ContDiff ℝ ∞ u) (p : P n) (i j : Fin n) :
    d2 (fun x => u (x,p.2)) i j p.1 = PG.rx (fun q => PG.rx u q j) p i := by
  unfold d2
  have he : (fun x => d1 (fun z => u (z,p.2)) j x) = fun x => PG.rx u (x,p.2) j := by
    funext x
    exact (rx_fderiv_slice (hu.differentiable (by simp) (x,p.2)) j).symm
  change d1 (fun x => d1 (fun z => u (z,p.2)) j x) i p.1 = _
  rw [he]
  exact (rx_fderiv_slice ((contDiff_rx hu j).differentiable (by simp) p) i).symm

private theorem d2_real_slice_snd {u : P n → ℝ} (hu : ContDiff ℝ ∞ u) (p : P n) (i j : Fin n) :
    d2 (fun y => u (p.1,y)) i j p.2 = PG.ry (fun q => PG.ry u q j) p i := by
  unfold d2
  have he : (fun y => d1 (fun z => u (p.1,z)) j y) = fun y => PG.ry u (p.1,y) j := by
    funext y
    exact (ry_fderiv_slice (hu.differentiable (by simp) (p.1,y)) j).symm
  change d1 (fun y => d1 (fun z => u (p.1,z)) j y) i p.2 = _
  rw [he]
  exact (ry_fderiv_slice ((contDiff_ry hu j).differentiable (by simp) p) i).symm

private theorem christoffel_contDiffAt (C : Collar n) (m : ℕ) {s : ℝ} (hs : 0 < s)
    (j : Fin 2) {x : E n} (hx : x ∈ C.Ωc) (a b c : Fin n) :
    ContDiffAt ℝ 1 (fun y => christoffel (C.h m s j) y a b c) x := by
  have hg (i k) : ContDiffAt ℝ 2 (fun y => C.h m s j y i k) x :=
    (((collar_h_smoothElliptic C m hs j).1 i k).contDiffAt
      (C.Ωc.isOpen.mem_nhds hx)).of_le (by simp)
  have hd (i k t) : ContDiffAt ℝ 1 (d1 (fun y => C.h m s j y i k) t) x :=
    ((hg i k).fderiv_right (m := 1) (by norm_num)).clm_apply contDiffAt_const
  unfold christoffel
  refine contDiffAt_const.mul (ContDiffAt.sum fun l _ => ?_)
  exact ((collar_h_inv_entry C m hs j hx a l).of_le (by simp)).mul
    (((hd c l b).add (hd b l c)).sub (hd b c l))

private theorem lap_slice_fst_contDiffAt (C : Collar n) (m : ℕ) {s : ℝ} (hs : 0 < s)
    {p : P n} (hx : p.1 ∈ C.Ωc) {u : P n → ℝ} (hu : ContDiff ℝ ∞ u) :
    ContDiffAt ℝ 1 (fun q : P n => lap (C.h m s 0) (fun x => u (x,q.2)) q.1) p := by
  let g := C.h m s 0
  have he : (fun q : P n => lap g (fun x => u (x,q.2)) q.1) =
      fun q => ∑ i, ∑ j, (g q.1)⁻¹ i j * (PG.rx (fun z => PG.rx u z j) q i -
        ∑ k, christoffel g q.1 k i j * PG.rx u q k) := by
    funext q
    rw [D4X.lap_eq]
    simp only [D4X.hessMat, d2_real_slice_fst hu q, ← rx_fderiv_slice (hu.differentiable (by simp) q)]
  rw [he]
  refine ContDiffAt.sum fun i _ => ContDiffAt.sum fun j _ => ?_
  have hi : ContDiffAt ℝ 1 (fun q : P n => (g q.1)⁻¹ i j) p :=
    ((collar_h_inv_entry C m hs 0 hx i j).of_le (by simp)).comp p contDiffAt_fst
  have hd : ContDiffAt ℝ 1 (fun q => PG.rx (fun z => PG.rx u z j) q i) p :=
    ((contDiff_rx (contDiff_rx hu j) i).of_le (by simp)).contDiffAt
  refine hi.mul (hd.sub (ContDiffAt.sum fun k _ => ?_))
  exact ((christoffel_contDiffAt C m hs 0 hx k i j).comp p contDiffAt_fst).mul
    (((contDiff_rx hu k).of_le (by simp : (1 : ℕ∞ω) ≤ ∞)).contDiffAt)

private theorem lap_slice_snd_contDiffAt (C : Collar n) (m : ℕ) {s : ℝ} (hs : 0 < s)
    {p : P n} (hy : p.2 ∈ C.Ωc) {u : P n → ℝ} (hu : ContDiff ℝ ∞ u) :
    ContDiffAt ℝ 1 (fun q : P n => lap (C.h m s 1) (fun y => u (q.1,y)) q.2) p := by
  let g := C.h m s 1
  have he : (fun q : P n => lap g (fun y => u (q.1,y)) q.2) =
      fun q => ∑ i, ∑ j, (g q.2)⁻¹ i j * (PG.ry (fun z => PG.ry u z j) q i -
        ∑ k, christoffel g q.2 k i j * PG.ry u q k) := by
    funext q
    rw [D4X.lap_eq]
    simp only [D4X.hessMat, d2_real_slice_snd hu q, ← ry_fderiv_slice (hu.differentiable (by simp) q)]
  rw [he]
  refine ContDiffAt.sum fun i _ => ContDiffAt.sum fun j _ => ?_
  have hi : ContDiffAt ℝ 1 (fun q : P n => (g q.2)⁻¹ i j) p :=
    ((collar_h_inv_entry C m hs 1 hy i j).of_le (by simp)).comp p contDiffAt_snd
  have hd : ContDiffAt ℝ 1 (fun q => PG.ry (fun z => PG.ry u z j) q i) p :=
    ((contDiff_ry (contDiff_ry hu j) i).of_le (by simp)).contDiffAt
  refine hi.mul (hd.sub (ContDiffAt.sum fun k _ => ?_))
  exact ((christoffel_contDiffAt C m hs 1 hy k i j).comp p contDiffAt_snd).mul
    (((contDiff_ry hu k).of_le (by simp : (1 : ℕ∞ω) ≤ ∞)).contDiffAt)

private theorem realPrincipalDensity_zero_off {C : Collar n} {m : ℕ} {s : ℝ} {u : P n → ℝ}
    {p : P n} (hp : p ∉ tsupport u) :
    realPrincipalGradientDensity C m s u p = 0 ∧ realPrincipalMassDensity C m s u p = 0 ∧
      realPrincipalLaplaceDensity C m s u p = 0 := by
  have h₀ : u p = 0 := image_eq_zero_of_notMem_tsupport hp
  have hzero := notMem_tsupport_iff_eventuallyEq.mp hp
  have hx : (fun x : E n => u (x,p.2)) =ᶠ[𝓝 p.1] fun _ => 0 :=
    ((continuous_id.prodMk continuous_const).continuousAt (x := p.1)).tendsto.eventually hzero
  have hy : (fun y : E n => u (p.1,y)) =ᶠ[𝓝 p.2] fun _ => 0 :=
    ((continuous_const.prodMk continuous_id).continuousAt (x := p.2)).tendsto.eventually hzero
  have hx1 (i : Fin n) : d1 (fun x => u (x,p.2)) i p.1 = 0 := by simp [d1, hx.fderiv_eq]
  have hy1 (i : Fin n) : d1 (fun y => u (p.1,y)) i p.2 = 0 := by simp [d1, hy.fderiv_eq]
  have hlap (g : MetricField n) (x : E n) : lap g (fun _ => 0) x = 0 := by
    simp [D4X.lap_eq, D4X.hessMat, d1, d2]
  simp [realPrincipalGradientDensity, realPrincipalMassDensity, realPrincipalLaplaceDensity,
    principalGradientSq, dxGrad, dyGrad, gInner, gradVec, hx1, hy1, h₀, D4X.lap_congr hx,
    D4X.lap_congr hy, hlap]

private theorem realPrincipalDensity_contDiffAt (C : Collar n) (m : ℕ) {s : ℝ} (hs : 0 < s)
    {p : P n} (hx : p.1 ∈ C.Ωc) (hy : p.2 ∈ C.Ωc)
    (hL : 0 < C.ell m s p) (hl : ContDiffAt ℝ ∞ (C.ell m s) p) {u : P n → ℝ}
    (hu : ContDiff ℝ ∞ u) :
    ContDiffAt ℝ 1 (realPrincipalGradientDensity C m s u) p ∧
      ContDiffAt ℝ 1 (realPrincipalMassDensity C m s u) p ∧
      ContDiffAt ℝ 1 (realPrincipalLaplaceDensity C m s u) p := by
  let h := C.h m s 0
  let g := C.h m s 1
  have hρ : ContDiffAt ℝ 1 (fun q : P n => Jg h q.1 * Jg g q.2) p := by
    have h₁ := (contDiffOn_Jg (collar_h_smoothElliptic C m hs 0)).contDiffAt
      (C.Ωc.isOpen.mem_nhds hx)
    have h₂ := (contDiffOn_Jg (collar_h_smoothElliptic C m hs 1)).contDiffAt
      (C.Ωc.isOpen.mem_nhds hy)
    exact ((h₁.comp p contDiffAt_fst).mul (h₂.comp p contDiffAt_snd)).of_le (by simp)
  have hW : ContDiffAt ℝ 1 (C.W₀ m s) p :=
    (Real.contDiffAt_rpow_const_of_ne hL.ne').comp p (hl.of_le (by simp))
  have ha : ContDiffAt ℝ 1 (fun q : P n => radialEnergyWeight C m s q.2) p :=
    ((radialEnergyWeight_contDiffAt C m hs hy).of_le (by simp : (1 : ℕ∞ω) ≤ ∞)).comp p contDiffAt_snd
  have hu1 : ContDiffAt ℝ 1 u p := (hu.of_le (by simp : (1 : ℕ∞ω) ≤ ∞)).contDiffAt
  have hu2 : ContDiffAt ℝ 2 u p := (hu.of_le (by simp : (2 : ℕ∞ω) ≤ ∞)).contDiffAt
  have hdf (j : Fin n) := dxGrad_contDiffAt
    (fun i j => (collar_h_inv_entry C m hs 0 hx i j).of_le (by simp)) hu2 j
  have hdg (j : Fin n) := dyGrad_contDiffAt
    (fun i j => (collar_h_inv_entry C m hs 0 hy i j).of_le (by simp)) hu2 j
  have hP : ContDiffAt ℝ 1 (fun q : P n =>
      gInner h q.1 (dxGrad h u q) (dxGrad h u q)) p := by
    unfold gInner
    refine ContDiffAt.sum fun i _ => ContDiffAt.sum fun j _ => ?_
    have hh : ContDiffAt ℝ 1 (fun q : P n => h q.1 i j) p :=
      ((((collar_h_smoothElliptic C m hs 0).1 i j).contDiffAt
        (C.Ωc.isOpen.mem_nhds hx)).comp p contDiffAt_fst).of_le (by simp)
    exact (hh.mul (hdf i)).mul (hdf j)
  have hQ : ContDiffAt ℝ 1 (fun q : P n =>
      gInner h q.2 (dyGrad h u q) (dyGrad h u q)) p := by
    unfold gInner
    refine ContDiffAt.sum fun i _ => ContDiffAt.sum fun j _ => ?_
    have hh : ContDiffAt ℝ 1 (fun q : P n => h q.2 i j) p :=
      ((((collar_h_smoothElliptic C m hs 0).1 i j).contDiffAt
        (C.Ωc.isOpen.mem_nhds hy)).comp p contDiffAt_snd).of_le (by simp)
    exact (hh.mul (hdg i)).mul (hdg j)
  have hL2 : ContDiffAt ℝ 1 (fun q => (C.ell m s q) ^ 2) p :=
    (hl.of_le (by simp : (1 : ℕ∞ω) ≤ ∞)).pow 2
  refine ⟨hρ.mul ((hW.mul ha).mul (hP.add hQ)),
    hρ.mul (((hW.mul ha).div hL2 (pow_ne_zero _ hL.ne')).mul (hu1.pow 2)), ?_⟩
  exact hρ.mul (hW.mul (((lap_slice_fst_contDiffAt C m hs hx hu).pow 2).add
    ((lap_slice_snd_contDiffAt C m hs hy hu).pow 2)))

theorem principal_real_energy (K : ℕ → ℝ) (hn : 2 ≤ n) (C₀ : ℝ) :
    ∃ D : ℝ, 0 ≤ D ∧ ∃ m₀ : ℕ, ∀ m ≥ m₀, ∀ s ∈ Ioc (0 : ℝ) 1, ∀ C : Collar n, C.Bounded K →
      C.MetricBound C₀ m s → ∀ u : P n → ℝ, ContDiff ℝ ∞ u →
      HasCompactSupport u → tsupport u ⊆ energyOuter C m s →
      let μ := volume.restrict (C.Ωs m s)
      let F := realPrincipalLaplaceDensity C m s u
      let G := fun p => realPrincipalGradientDensity C m s u p + realPrincipalMassDensity C m s u p
      Integrable G μ ∧ Integrable F μ ∧ (∀ᵐ p ∂μ, 0 ≤ G p) ∧ (∀ᵐ p ∂μ, 0 ≤ F p) ∧
      (∫⁻ p, ENNReal.ofReal (G p) ∂μ) ≤ ENNReal.ofReal D * ∫⁻ p, ENNReal.ofReal (F p) ∂μ := by
  obtain ⟨mG, hG⟩ := energy_domain_geometry (n := n) K hn
  obtain ⟨a, b, q, D, ha, hb, hq, hD, mP, hP⟩ := principal_pointwise_currents K hn C₀
  obtain ⟨mI, hI⟩ := principal_divergence_integrals (n := n) K hn
  have hDq := div_nonneg hD hq.le
  refine ⟨D/q, hDq, mG+mP+mI+1, fun m hm s hs C hC hMB u hu huc huS => ?_⟩
  dsimp only
  let S := C.Ωs m s
  let U := energyIntegrationDomain C m s
  let μ := volume.restrict S
  let G := realPrincipalGradientDensity C m s u
  let H := realPrincipalMassDensity C m s u
  let F := realPrincipalLaplaceDensity C m s u
  have hu2 := hu.of_le (show (2 : ℕ∞ω) ≤ ∞ by simp)
  obtain ⟨hS, hSd, hGeom⟩ := hG m (by omega) s hs C hC
  have hK : tsupport u ∩ closure S ⊆ U := fun p hp => hSd ⟨hp.2, huS hp.1⟩
  have hU : IsOpen U := isOpen_energyIntegrationDomain C m s
  have hCont (p) (hp : p ∈ U) :
      ContDiffAt ℝ 1 G p ∧ ContDiffAt ℝ 1 H p ∧ ContDiffAt ℝ 1 F p := by
    obtain ⟨_, _, hx, hy, hL, hl⟩ := hGeom p hp
    exact realPrincipalDensity_contDiffAt C m hs.1 hx hy hL hl hu
  have hGi : Integrable G μ :=
    integrableOn_supported_near hS.measurableSet hU huc hK
      (fun p hp => (hCont p hp).1.continuousAt.continuousWithinAt)
      (fun _ hp => (realPrincipalDensity_zero_off hp).1)
  have hHi : Integrable H μ :=
    integrableOn_supported_near hS.measurableSet hU huc hK
      (fun p hp => (hCont p hp).2.1.continuousAt.continuousWithinAt)
      (fun _ hp => (realPrincipalDensity_zero_off hp).2.1)
  have hFi : Integrable F μ :=
    integrableOn_supported_near hS.measurableSet hU huc hK
      (fun p hp => (hCont p hp).2.2.continuousAt.continuousWithinAt)
      (fun _ hp => (realPrincipalDensity_zero_off hp).2.2)
  obtain ⟨hT, hR, hJ, hTi, hRi, hJi⟩ := hI m (by omega) s hs C hC u hu2 huc huS
  have hComb : ∀ᵐ p ∂μ, q * (G p + H p) ≤ tangentDivergence C m s u p +
      a * radialDivergence C m s u p + b * hardyDivergence C m s u p + D * F p := by
    filter_upwards [ae_restrict_mem hS.measurableSet] with p hp
    exact hP m (by omega) s hs C hC hMB p hp u hu2.contDiffAt
  have hEst := combined_current_energy hGi hHi hFi hT hR hJ ha hb hq hTi hRi.le hJi hComb
  have hFi0 : ∀ᵐ p ∂μ, 0 ≤ F p := by
    apply ae_of_all
    intro p
    simp only [F, realPrincipalLaplaceDensity]
    have hρ : 0 ≤ Jg (C.h m s 0) p.1 * Jg (C.h m s 1) p.2 :=
      mul_nonneg (Real.sqrt_nonneg ((C.h m s 0 p.1).det))
      (Real.sqrt_nonneg ((C.h m s 1 p.2).det))
    have hW : 0 ≤ C.W₀ m s p := by
      unfold Collar.W₀ Collar.ell cdist
      exact Real.rpow_nonneg ENNReal.toReal_nonneg _
    positivity
  have hGi0 : ∀ᵐ p ∂μ, 0 ≤ G p + H p := by
    filter_upwards [ae_restrict_mem hS.measurableSet] with p hp
    have hpU : p ∈ U := hSd ⟨subset_closure hp, hp.1, hp.2.2.2⟩
    obtain ⟨_, hNear, hx, hy, _, _⟩ := hGeom p hpU
    have h₁ := (collar_h_smoothElliptic C m hs.1 0).2 _ hx
    have h₂ := (collar_h_smoothElliptic C m hs.1 0).2 _ hy
    have hp1 : 0 ≤ gInner (C.h m s 0) p.1 (dxGrad (C.h m s 0) u p) (dxGrad (C.h m s 0) u p) := by
      rw [PG.gInner_eq]
      simpa using h₁.posSemidef.dotProduct_mulVec_nonneg _
    have hp2 : 0 ≤ gInner (C.h m s 0) p.2 (dyGrad (C.h m s 0) u p) (dyGrad (C.h m s 0) u p) := by
      rw [PG.gInner_eq]
      simpa using h₂.posSemidef.dotProduct_mulVec_nonneg _
    have hρ : 0 ≤ Jg (C.h m s 0) p.1 * Jg (C.h m s 1) p.2 :=
      mul_nonneg (Real.sqrt_nonneg ((C.h m s 0 p.1).det))
      (Real.sqrt_nonneg ((C.h m s 1 p.2).det))
    have hβ := D4Local.beta_pos_Y C (m := m) (by omega) hs hNear.1
    have hW : 0 ≤ C.W₀ m s p := Real.rpow_nonneg (zero_lt_one.trans hp.2.2.1).le _
    simp only [G, H, realPrincipalGradientDensity, realPrincipalMassDensity, principalGradientSq,
      radialEnergyWeight]
    positivity
  have hGHi : Integrable (fun p => G p + H p) μ := hGi.add hHi
  refine ⟨hGHi, hFi, hGi0, hFi0, ?_⟩
  have he₁ := ofReal_integral_eq_lintegral_ofReal hGHi hGi0
  have he₂ := ofReal_integral_eq_lintegral_ofReal hFi hFi0
  rw [← he₁, ← he₂, ← ENNReal.ofReal_mul hDq]
  exact ENNReal.ofReal_le_ofReal hEst

end LocalCalderon.Thm21.Geom.Energy
