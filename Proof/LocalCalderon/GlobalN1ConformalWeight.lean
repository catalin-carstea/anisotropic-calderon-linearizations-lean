module

public import Proof.LocalCalderon.GlobalN1SignedCollar
public import Proof.LocalCalderon.GlobalN1GaugeRealize
public import Proof.LocalCalderon.GlobalN1CollarGauge
import Mathlib

/-! # Realize the signed conformal weight as a global normalized weight -/

@[expose] public section
noncomputable section
namespace LocalCalderon.GlobalN1

open Set Filter
open LocalCalderon.Global LocalCalderon.Global.Cap LocalCalderon.Global.N2 Normal
open scoped ContDiff Manifold Topology
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

variable {m : ℕ} {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace (m + 1)) M] [IsManifold (𝓡∂ (m + 1)) ∞ M]

local notation "J" => 𝓡∂ (m + 1)
local notation "F" => E (m + 1)
local notation "X" => ((Fin m → ℝ) × ℝ)
local notation "Ie" => 𝓘(ℝ, F)
local notation "Ix" => 𝓘(ℝ, X)
local notation "Rr" => 𝓘(ℝ, ℝ)

theorem fderiv_zero_of_face_constant {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {u : Y × ℝ → ℝ} (hu : ContDiff ℝ ∞ u) {z : Y}
    (hf : ∀ w, u (w, 0) = 1) (hN : deriv (fun t => u (z, t)) 0 = 0) :
    fderiv ℝ u (z, 0) = 0 := by
  let e : Y →L[ℝ] Y × ℝ := ContinuousLinearMap.inl ℝ Y ℝ
  have hd := hu.differentiable (by simp)
  have he : u ∘ e = 1 := funext hf
  have hT := fderiv_comp z (hd (e z)) (e.differentiableAt (x := z))
  rw [he, show e z = (z, 0) from rfl, e.fderiv] at hT
  have hTc : fderiv ℝ (1 : Y → ℝ) z = 0 := fderiv_const_apply _
  rw [hTc] at hT
  have hT₀ (v : Y) : fderiv ℝ u (z, 0) (v, 0) = 0 := by
    have h := congrArg (fun L : Y →L[ℝ] ℝ => L v) hT
    exact h.symm
  let γ : ℝ → Y × ℝ := fun t => (z, t)
  have hγ : HasDerivAt γ (0, 1) 0 := by
    exact (hasDerivAt_const (x := (0 : ℝ)) z).prodMk (hasDerivAt_id 0)
  have h := ((hd (z, 0)).hasFDerivAt.comp_hasDerivAt 0 hγ).deriv
  have hN₀ : fderiv ℝ u (z, 0) (0, 1) = 0 := h.symm.trans hN
  apply ContinuousLinearMap.ext
  intro v
  change fderiv ℝ u (z, 0) v = 0
  have hv : v = (v.1, 0) + v.2 • ((0, 1) : Y × ℝ) := by
    ext <;> simp
  rw [hv, map_add, map_smul, hT₀, hN₀, smul_zero, add_zero]

theorem exists_conformal_normalizing_weight [CompactSpace M]
    (D : ProductBoundaryChart (m + 1) M) (C : Collar m)
    {y₀ : F} (hy₀ : y₀ ∈ modelChartTarget D) :
    ∃ (c : M → ℝ) (c₀ : X → ℝ) (W : Set F), ContMDiff J Rr ∞ c ∧
      (∀ x, 0 < c x) ∧ EqOn c 1 ((J).boundary M) ∧
      (∀ x ∈ (J).boundary M, mfderiv J Rr c x = 0) ∧
      ContDiff ℝ ∞ c₀ ∧ (∀ p, 0 < c₀ p) ∧
      (∀ k : ℕ, ∀ x : Fin m → ℝ,
        iteratedDeriv k (fun t => -lapC C c₀ (x, t) + (C.q x t).re * c₀ (x, t)) 0 = 0) ∧
      IsOpen W ∧ y₀ ∈ W ∧
      EqOn (c ∘ modelChartInverse D) (c₀ ∘ (plainCollar m).symm) (W ∩ modelChartTarget D) := by
  obtain ⟨c₀, hc₀, hc₀p, hc₀f, hc₀N, hJets⟩ := collar_pos_normal_laplacian_jets C
  let ψ : M → X := (plainCollar m).symm ∘ nativeRead D
  let u : M → ℝ := fun x => c₀ (ψ x) - 1
  let x₀ := modelChartInverse D y₀
  have hx₀ : x₀ ∈ D.coord.source := D.coord.map_target hy₀
  have hψ : ContMDiffOn J Ix ∞ ψ D.coord.source :=
    (plainCollar m).symm.contDiff.contMDiff.comp_contMDiffOn (nativeRead_smooth D)
  have hu : ContMDiffOn J Rr ∞ u D.coord.source :=
    (hc₀.contMDiff.comp_contMDiffOn hψ).sub contMDiffOn_const
  have hzero (x : M) (hx : x ∈ (J).boundary M ∩ D.coord.source) :
      u x = 0 ∧ mfderiv J Rr u x = 0 ∧ (0 : ℂ) = 0 := by
    have hheight : (ψ x).2 = 0 := by
      rw [← plainCollar_height, show plainCollar m (ψ x) = nativeRead D x from
        (plainCollar m).apply_symm_apply _]
      change ((splitL (m + 1)).symm (D.coord x)) 0 = 0
      rw [splitL_symm_zero', productChart_height_zero_of_boundary D hx.2 hx.1]
    have hψx : ψ x = ((ψ x).1, 0) := Prod.ext rfl hheight
    have huv : u x = 0 := by
      change c₀ (ψ x) - 1 = 0
      rw [hψx, hc₀f, sub_self]
    refine ⟨huv, ?_, rfl⟩
    have h0 : fderiv ℝ c₀ (ψ x) = 0 :=
      hψx.symm ▸ fderiv_zero_of_face_constant hc₀ hc₀f (hc₀N (ψ x).1)
    have hmf : mfderiv Ix Rr c₀ (ψ x) = 0 := by
      rw [mfderiv_eq_fderiv, h0, ContinuousLinearMap.zero_comp, ContinuousLinearMap.comp_zero]
    have hmd := ((hc₀.contMDiff.comp_contMDiffOn hψ).contMDiffAt
      (D.open_source.mem_nhds hx.2)).mdifferentiableAt (by simp)
    have hcst : MDifferentiableAt J Rr (fun _ : M => (1 : ℝ)) x := mdifferentiableAt_const
    change mfderiv J Rr ((c₀ ∘ ψ) - fun _ : M => (1 : ℝ)) x = 0
    rw [mfderiv_sub hmd hcst, mfderiv_const, sub_zero, mfderiv_comp x
      (hc₀.contMDiff.mdifferentiable (by simp) _) ((hψ.contMDiffAt
        (D.open_source.mem_nhds hx.2)).mdifferentiableAt (by simp)),
      hmf, ContinuousLinearMap.zero_comp]
  have hpos (x : M) (_ : x ∈ D.coord.source) : 0 < 1 + u x := by
    change 0 < 1 + (c₀ (ψ x) - 1)
    linarith [hc₀p (ψ x)]
  obtain ⟨c, _, hc, _, hp, _, hcB, _, hdc, hcx, _⟩ :=
    exists_global_normalizing_weights (isCompact_singleton (x := x₀))
      (singleton_subset_iff.mpr hx₀) D.open_source hu (ℓ := 0) contMDiffOn_const hpos hzero
  have hcx₀ : c =ᶠ[𝓝 x₀] fun x => 1 + u x := by
    simpa only [nhdsSet_singleton] using hcx
  obtain ⟨G, hGe, hGo, hxG⟩ := mem_nhds_iff.mp hcx₀
  have hpre : (modelChartInverse D) ⁻¹' G ∈ 𝓝[modelChartTarget D] y₀ :=
    ((modelChartInverse_contMDiffOn D).continuousOn y₀ hy₀).preimage_mem_nhdsWithin
      (hGo.mem_nhds hxG)
  obtain ⟨T, hT, hTT⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp hpre
  obtain ⟨W, hWT, hW, hyW⟩ := mem_nhds_iff.mp hT
  refine ⟨c, c₀, W, hc, hp, hcB, hdc, hc₀, hc₀p, hJets, hW, hyW, ?_⟩
  intro y hy
  have hEq : c (modelChartInverse D y) = 1 + u (modelChartInverse D y) :=
    hGe (hTT ⟨hWT hy.1, hy.2⟩)
  have hinv : nativeRead D (modelChartInverse D y) = y := by
    change (splitL (m + 1)).symm (D.coord (D.coord.symm (splitL (m + 1) y))) = y
    rw [D.coord.right_inv hy.2, (splitL (m + 1)).symm_apply_apply]
  change c (modelChartInverse D y) = c₀ ((plainCollar m).symm y)
  rw [hEq]
  change 1 + (c₀ ((plainCollar m).symm (nativeRead D (modelChartInverse D y))) - 1) = _
  rw [hinv]
  ring

end LocalCalderon.GlobalN1
