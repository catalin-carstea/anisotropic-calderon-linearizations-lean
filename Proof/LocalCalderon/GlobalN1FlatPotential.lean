module

public import Proof.LocalCalderon.GlobalN1ConformalWeight
import Proof.LocalCalderon.GlobalN1BFlat
import Mathlib

/-! # Real potential jets under the actual positive conformal gauge -/

@[expose] public section
noncomputable section
namespace LocalCalderon.GlobalN1

open Set Filter LocalCalderon.Global.N2
open LocalCalderon.Global LocalCalderon.Global.Cap
open LocalCalderon.GlobalN1.Normal
open scoped ContDiff Manifold Topology
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

variable {m : ℕ} {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace (m + 1)) M] [IsManifold (𝓡∂ (m + 1)) ∞ M]

local notation "J" => 𝓡∂ (m + 1)
local notation "F" => E (m + 1)
local notation "X" => ((Fin m → ℝ) × ℝ)
local notation "Rr" => 𝓘(ℝ, ℝ)

theorem iteratedFDeriv_normal_line {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {f : Y × ℝ → ℝ} {z : Y} {O : Set (Y × ℝ)} (hO : IsOpen O)
    (hf : ContDiffOn ℝ ∞ f O) (hz : (z, 0) ∈ O) (k : ℕ) :
    iteratedFDeriv ℝ k f (z, 0) (fun _ => (0, 1)) =
      iteratedDeriv k (fun t => f (z, t)) 0 := by
  let v : Y × ℝ := (z, 0)
  let W := (fun x : Y × ℝ => v + x) ⁻¹' O
  let f₁ : Y × ℝ → ℝ := fun x => f (v + x)
  let ℓ : ℝ →L[ℝ] Y × ℝ := ContinuousLinearMap.inr ℝ Y ℝ
  have hW : IsOpen W := hO.preimage (continuous_const.add continuous_id)
  have hℓ : ℓ 0 ∈ W := by change v + ℓ 0 ∈ O; simpa using hz
  have hf₁ : ContDiffOn ℝ ∞ f₁ W :=
    hf.comp (contDiffOn_const.add contDiffOn_id) (fun _ hx => hx)
  have hh := ℓ.iteratedFDerivWithin_comp_right hf₁ hW.uniqueDiffOn
    (hW.preimage ℓ.continuous).uniqueDiffOn (x := 0) hℓ (i := k) (by simp)
  rw [iteratedFDerivWithin_of_isOpen k (hW.preimage ℓ.continuous) (show 0 ∈ ℓ ⁻¹' W from hℓ),
    iteratedFDerivWithin_of_isOpen k hW hℓ] at hh
  have hshift : iteratedFDeriv ℝ k f₁ (ℓ 0) = iteratedFDeriv ℝ k f (z, 0) := by
    rw [ℓ.map_zero]
    exact (iteratedFDeriv_comp_add_left k v 0).trans (congrArg (iteratedFDeriv ℝ k f) (add_zero v))
  rw [hshift] at hh
  have he : f₁ ∘ ℓ = fun t => f (z, t) := by funext t; change f (v + (0, t)) = _; simp [v]
  rw [he] at hh
  have hh' := congrArg (fun H : ℝ [×k]→L[ℝ] ℝ => H (fun _ => 1)) hh
  rw [iteratedDeriv_eq_iteratedFDeriv]
  exact hh'.symm

def conformalNumerator (C : Collar m) (c₀ : X → ℝ) : X → ℝ :=
  fun p => -lapC C c₀ p + (C.q p.1 p.2).re * c₀ p

theorem conformalNumerator_contDiffOn (C : Collar m) {c₀ : X → ℝ} (hc₀ : ContDiff ℝ ∞ c₀) :
    ContDiffOn ℝ ∞ (conformalNumerator C c₀) (domC C) := by
  rw [show conformalNumerator C c₀ = Lop (collarCoef C) c₀ from (Lop_collarCoef C c₀).symm]
  exact Lop_smooth (collarCoef_good C) hc₀.contDiffOn

theorem conformalNumerator_sameJet_zero (C : Collar m) {c₀ : X → ℝ} (hc₀ : ContDiff ℝ ∞ c₀)
    (hjets : ∀ k : ℕ, ∀ x : Fin m → ℝ,
      iteratedDeriv k (fun t => conformalNumerator C c₀ (x, t)) 0 = 0)
    (x : Fin m → ℝ) :
    SameJetWithin {p : X | 0 ≤ p.2} (conformalNumerator C c₀) 0 (x, 0) := by
  let ℓ : X →L[ℝ] ℝ := ContinuousLinearMap.snd ℝ (Fin m → ℝ) ℝ
  let e : X := (0, 1)
  let S : Set X := {p : X | 0 ≤ p.2}
  have hh : S = {p | 0 ≤ ℓ p} := rfl
  have hS : UniqueDiffOn ℝ S := by
    rw [hh]
    have h' := Jets.hs_uniqueDiffOn ℓ e (show ℓ e = 1 from rfl) univ isOpen_univ
    simpa [Jets.hs] using h'
  have h := Jets.flat_of_normal_jets_abstract (ℓ := ℓ) (e := e)
    (show ℓ e = 1 from rfl) (isOpen_domC C)
    ((conformalNumerator_contDiffOn C hc₀).mono inter_subset_right) ?_
  · intro k
    have hd := h k (x, 0) (face_domC C x) (show ℓ (x, 0) = 0 from rfl)
    have h0 : iteratedFDerivWithin ℝ k (0 : X → ℝ) S (x, 0) = 0 := by
      simp only [iteratedFDerivWithin_zero, Pi.zero_apply]
    exact (hh.symm ▸ hd).trans h0.symm
  · intro k p hp hp0
    have hp' : p = (p.1, 0) := Prod.ext rfl hp0
    have hc := (conformalNumerator_contDiffOn C hc₀).contDiffAt ((isOpen_domC C).mem_nhds hp)
    have hs' : p ∈ S := by change 0 ≤ ℓ p; rw [hp0]
    rw [← hh, iteratedFDerivWithin_eq_iteratedFDeriv hS (hc.of_le (by simp)) hs', hp']
    exact (iteratedFDeriv_normal_line (isOpen_domC C) (conformalNumerator_contDiffOn C hc₀)
      (face_domC C p.1) k).trans (hjets k p.1)

theorem signed_electric_gauge_sameJet_zero (C : Collar m) {c₀ : X → ℝ}
    (hc₀ : ContDiff ℝ ∞ c₀) (hp : ∀ x, 0 < c₀ x)
    (hjets : ∀ k : ℕ, ∀ x : Fin m → ℝ,
      iteratedDeriv k (fun t => conformalNumerator C c₀ (x, t)) 0 = 0)
    (β : ℝ) (x : Fin m → ℝ) :
    SameJetWithin {p : X | 0 ≤ p.2} (fun p => c₀ p ^ β * conformalNumerator C c₀ p) 0 (x, 0) := by
  let S : Set X := {p : X | 0 ≤ p.2}
  let ℓ : X →L[ℝ] ℝ := ContinuousLinearMap.snd ℝ (Fin m → ℝ) ℝ
  have hu : UniqueDiffOn ℝ S := by
    have h' := Jets.hs_uniqueDiffOn ℓ (0, 1) (show ℓ (0, 1) = 1 from rfl) univ isOpen_univ
    simpa [Jets.hs, S, ℓ] using h'
  have hx : (x, 0) ∈ S := by simp [S]
  let b : X → ℝ := fun p => c₀ p ^ β
  have hb : ContDiff ℝ ∞ b := contDiff_iff_contDiffAt.2 fun p =>
    (Real.contDiffAt_rpow_const_of_ne (p := β) (hp p).ne').comp p (hc₀.contDiffAt (x := p))
  have hF : ContDiffWithinAt ℝ ∞ (conformalNumerator C c₀) S (x, 0) :=
    ((conformalNumerator_contDiffOn C hc₀).contDiffAt
      ((isOpen_domC C).mem_nhds (face_domC C x))).contDiffWithinAt
  have hh := conformalNumerator_sameJet_zero C hc₀ hjets x
  have hb' : ContDiffWithinAt ℝ ∞ b S (x, 0) := hb.contDiffAt.contDiffWithinAt
  have h0 : ContDiffWithinAt ℝ ∞ (0 : X → ℝ) S (x, 0) := contDiffWithinAt_const
  have hP := SameJetWithin.prod (f := b) (f' := b) (fun _ => rfl) hh hb' hb' hF h0 hu hx
  have hmul : ContDiff ℝ ∞ (fun p : ℝ × ℝ => p.1 * p.2) := contDiff_fst.mul contDiff_snd
  have he := hP.congr_comp hmul (hb'.prodMk hF) (hb'.prodMk h0) hu hx
  have hzero : (fun p : X => b p * (0 : ℝ)) = (0 : X → ℝ) := funext fun _ => mul_zero _
  change SameJetWithin S (fun p => b p * conformalNumerator C c₀ p)
    (fun p => b p * (0 : ℝ)) (x, 0) at he
  rwa [hzero] at he

theorem electricGauge_flat_of_signed_laplace (D : ProductBoundaryChart (m + 1) M)
    (g : Metric (m + 1) M) (C : Collar m) (q : M → ℂ) (c : M → ℝ) {c₀ : X → ℝ}
    (hc₀ : ContDiff ℝ ∞ c₀) (hp : ∀ x, 0 < c₀ x)
    (hjets : ∀ k : ℕ, ∀ x : Fin m → ℝ,
      iteratedDeriv k (fun t => conformalNumerator C c₀ (x, t)) 0 = 0)
    {W : Set F} (hW : IsOpen W)
    (hc : EqOn (c ∘ modelChartInverse D) (c₀ ∘ (plainCollar m).symm) (W ∩ modelChartTarget D))
    (hq : EqOn (q ∘ modelChartInverse D)
      (fun y => C.q ((plainCollar m).symm y).1 ((plainCollar m).symm y).2)
      (W ∩ modelChartTarget D))
    (hL : EqOn (laplace g c ∘ modelChartInverse D) (lapC C c₀ ∘ (plainCollar m).symm)
      (W ∩ modelChartTarget D))
    {y : F} (hy : y ∈ W ∩ modelChartTarget D) (hface : y 0 = 0) :
    FlatAgree (fun z => (electricGaugePotential g q c (modelChartInverse D z)).re) 0 y := by
  let ψ := (plainCollar m).symm
  let β : ℝ := -(((m + 1 : ℕ) : ℝ) + 2) / (((m + 1 : ℕ) : ℝ) - 2)
  let f : X → ℝ := fun p => c₀ p ^ β * conformalNumerator C c₀ p
  let S : Set X := {p : X | 0 ≤ p.2}
  let ℓ : X →L[ℝ] ℝ := ContinuousLinearMap.snd ℝ (Fin m → ℝ) ℝ
  have hS : UniqueDiffOn ℝ S := by
    have h' := Jets.hs_uniqueDiffOn ℓ (0, 1) (show ℓ (0, 1) = 1 from rfl) univ isOpen_univ
    simpa [Jets.hs, S, ℓ] using h'
  have hp₂ : (ψ y).2 = 0 := by
    rw [← plainCollar_height, (plainCollar m).apply_symm_apply, hface]
  have hp' : ψ y = ((ψ y).1, 0) := Prod.ext rfl hp₂
  have hj : SameJetWithin S f 0 (ψ y) :=
    hp'.symm ▸ signed_electric_gauge_sameJet_zero C hc₀ hp hjets β (ψ y).1
  have hmap : MapsTo ψ (range J) S := by
    intro z hz
    change 0 ≤ (ψ z).2
    rw [← plainCollar_height, (plainCollar m).apply_symm_apply]
    exact mem_range_iff.1 hz
  have hyJ := (modelChartTarget_eq_range D ▸ hy.2).2
  have hF : ContDiffWithinAt ℝ ∞ f S (ψ y) := by
    have hb : ContDiffAt ℝ ∞ (fun p : X => c₀ p ^ β) (ψ y) :=
      (Real.contDiffAt_rpow_const_of_ne (p := β) (hp (ψ y)).ne').comp _ hc₀.contDiffAt
    have ho : ψ y ∈ domC C := hp'.symm ▸ face_domC C (ψ y).1
    exact (hb.mul ((conformalNumerator_contDiffOn C hc₀).contDiffAt
      ((isOpen_domC C).mem_nhds ho))).contDiffWithinAt
  have hJ := hj.comp hF contDiffWithinAt_const ψ.contDiff.contDiffAt.contDiffWithinAt
    hS (J).uniqueDiffOn hyJ hmap
  have he : EqOn (fun z => (electricGaugePotential g q c (modelChartInverse D z)).re) (f ∘ ψ)
      (W ∩ modelChartTarget D) := by
    intro z hz
    have hc' : c (modelChartInverse D z) = c₀ (ψ z) := hc hz
    have hq' : q (modelChartInverse D z) = C.q (ψ z).1 (ψ z).2 := hq hz
    have hl' : laplace g c (modelChartInverse D z) = lapC C c₀ (ψ z) := hL hz
    simp only [electricGaugePotential, Function.comp_apply, hc', hq', hl', f, β, conformalNumerator,
      Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.add_re, Complex.neg_re]
    ring
  let U := W ∩ (splitL (m + 1) ⁻¹' D.ambient)
  have hU : IsOpen U := hW.inter (D.open_ambient.preimage (splitL (m + 1)).continuous)
  have hUy : y ∈ U := ⟨hy.1, (modelChartTarget_eq_range D ▸ hy.2).1⟩
  have hpU : W ∩ modelChartTarget D = U ∩ range J := by
    rw [modelChartTarget_eq_range, inter_assoc]
  have hE : (fun z => (electricGaugePotential g q c (modelChartInverse D z)).re) =ᶠ[𝓝[range J] y]
      f ∘ ψ := by
    filter_upwards [mem_nhdsWithin_of_mem_nhds (hU.mem_nhds hUy), self_mem_nhdsWithin]
      with z hzU hzJ
    exact he (hpU.symm ▸ ⟨hzU, hzJ⟩)
  have hEqy := he hy
  exact fun k => (hE.iteratedFDerivWithin_eq hEqy k).trans (hJ k)

theorem flat_scalar_read_change_productChart (D D' : ProductBoundaryChart (m + 1) M)
    {u : M → ℝ} (hu : ContMDiff J Rr ∞ u) {z : F} (hz : z ∈ modelChartTarget D')
    (hx : modelChartInverse D' z ∈ D.coord.source)
    (hflat : FlatAgree (u ∘ modelChartInverse D) 0 (nativeRead D (modelChartInverse D' z))) :
    FlatAgree (u ∘ modelChartInverse D') 0 z := by
  let x := modelChartInverse D' z
  let φ : F → F := nativeRead D ∘ modelChartInverse D'
  let U := splitL (m + 1) ⁻¹' D.ambient
  let U' := splitL (m + 1) ⁻¹' D'.ambient
  let T := modelChartTarget D
  let T' := modelChartTarget D'
  let S := T' ∩ (modelChartInverse D') ⁻¹' D.coord.source
  have hU := D.open_ambient.preimage (splitL (m + 1)).continuous
  have hU' := D'.open_ambient.preimage (splitL (m + 1)).continuous
  have hT : T = U ∩ range J := modelChartTarget_eq_range D
  have hT' : T' = U' ∩ range J := modelChartTarget_eq_range D'
  have hS : z ∈ S := ⟨hz, hx⟩
  have hφT : MapsTo φ S T := fun _ hy => mapsTo_nativeRead_target D hy.2
  have hφ : ContDiffOn ℝ ∞ φ S := by
    apply contMDiffOn_iff_contDiffOn.mp
    exact (nativeRead_smooth D).comp ((modelChartInverse_contMDiffOn D').mono inter_subset_left)
      (fun _ hy => hy.2)
  have hU0 : IsOpen D.coord.source := D.open_source
  obtain ⟨V, hV, hv⟩ := continuousOn_iff'.mp (modelChartInverse_contMDiffOn D').continuousOn
    D.coord.source hU0
  have hSV : S = (V ∩ U') ∩ range J := by
    rw [show S = (modelChartInverse D') ⁻¹' D.coord.source ∩ T' from inter_comm ..,
      hv, modelChartTarget_eq_range D', inter_assoc]
  have hVo := hV.inter hU'
  have hzVo := (hSV ▸ hS).1
  have htφ : φ z ∈ T := hφT hS
  have hu₀ : ContDiffOn ℝ ∞ (u ∘ modelChartInverse D) T :=
    contMDiffOn_iff_contDiffOn.mp (hu.comp_contMDiffOn (modelChartInverse_contMDiffOn D))
  have hquick : SameJetWithin T (u ∘ modelChartInverse D) 0 (φ z) := by
    rw [hT]
    exact (show SameJetWithin (range J) (u ∘ modelChartInverse D) 0 (φ z) from hflat)
      |>.restrict_open hU (hT ▸ htφ).1
  have hun : UniqueDiffOn ℝ (range J) := (J).uniqueDiffOn
  have htD : UniqueDiffOn ℝ T := hT.symm ▸ (inter_comm U (range J)).symm ▸ hun.inter hU
  have hsD : UniqueDiffOn ℝ S := hSV.symm ▸ (inter_comm (V ∩ U') (range J)).symm ▸ hun.inter hVo
  have hk := hquick.comp (hu₀ _ htφ) contDiffWithinAt_const (hφ z hS) htD hsD hS hφT
  have he : EqOn ((u ∘ modelChartInverse D) ∘ φ) (u ∘ modelChartInverse D') S := by
    intro w hw
    exact congrArg u (modelChartInverse_nativeRead D hw.2)
  have he' := SameJetWithin.of_eventuallyEq
    (mem_of_superset self_mem_nhdsWithin (fun w hw => he hw)) (he hS)
  have hk' : SameJetWithin S (u ∘ modelChartInverse D') 0 z := fun k => (he' k).symm.trans (hk k)
  exact (hSV ▸ hk').of_restrict_open hVo hzVo

end LocalCalderon.GlobalN1
