module

public import Proof.LocalCalderon.GlobalN1GaugeRealize
public import Proof.LocalCalderon.GlobalN1NativeJetTransport
import Proof.LocalCalderon.GlobalN1CollarGauge
import TauCeti.Geometry.Manifold.PartitionOfUnity.Compact
import Mathlib

/-! # A genuine global magnetic gauge sets the normal component to zero locally -/

@[expose] public section
noncomputable section
namespace LocalCalderon.GlobalN1

open Set Filter
open LocalCalderon.Global LocalCalderon.Global.Cap
open scoped ContDiff Manifold Topology
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

variable {m : ℕ} {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace (m + 1)) M] [IsManifold (𝓡∂ (m + 1)) ∞ M]

local notation "J" => 𝓡∂ (m + 1)
local notation "F" => E (m + 1)
local notation "X" => (Zt (m + 1) × ℝ)
local notation "Ie" => 𝓘(ℝ, F)
local notation "Ix" => 𝓘(ℝ, X)
local notation "Cc" => 𝓘(ℝ, ℂ)

theorem native_scalar_normal_deriv (D : ProductBoundaryChart (m + 1) M)
    {u : M → ℂ} (hu : ContMDiff J Cc ∞ u) {K : X → ℂ} (hK : ContDiff ℝ ∞ K)
    {y : F} (hy : y ∈ modelChartTarget D)
    (he : u ∘ modelChartInverse D =ᶠ[𝓝[modelChartTarget D] y] K ∘ splitL (m + 1)) :
    modelChartMagneticWithin D (dform u) y 0 =
      deriv (fun s : ℝ => K ((splitL (m + 1) y).1, s)) (splitL (m + 1) y).2 := by
  let T := modelChartTarget D
  let f := K ∘ splitL (m + 1)
  have hψ := (modelChartInverse_contMDiffOn D y hy).mdifferentiableWithinAt (by simp)
  have hx := (hu.mdifferentiable (by simp)) (modelChartInverse D y)
  have hD := mfderiv_comp_mfderivWithin y hx hψ (modelChartTarget_uniqueMDiffWithinAt D hy)
  have hde := he.mfderivWithin_eq_of_mem (I := Ie) (I' := Cc) hy
  have hf : ContDiff ℝ ∞ f := hK.comp (splitL (m + 1)).contDiff
  have hT := uniqueMDiffWithinAt_iff_uniqueDiffWithinAt.mp (modelChartTarget_uniqueMDiffWithinAt D hy)
  have hcoord : (mfderivWithin Ie Cc f T y : F →L[ℝ] ℂ) = fderiv ℝ f y := by
    have hm : (mfderivWithin Ie Cc f T y : F →L[ℝ] ℂ) = fderivWithin ℝ f T y := by
      ext v
      rw [mfderivWithin_eq_fderivWithin]
      rfl
    rw [hm, (hf.differentiable (by simp) y).fderivWithin hT]
  have hread : modelChartMagneticWithin D (dform u) y 0 = fderiv ℝ f y (axis 0) := by
    have ha := congrArg (fun L : F →L[ℝ] ℂ => L (axis 0)) (hD.symm.trans (hde.trans hcoord))
    exact ha
  rw [hread]
  let p := splitL (m + 1) y
  let γ : ℝ → F := fun t => (splitL (m + 1)).symm (p.1, t)
  have hγ : HasDerivAt γ (axis 0) p.2 := by
    have h : HasDerivAt (fun t : ℝ => (p.1 : F) + t • axis 0) (axis 0) p.2 := by
      have h := (hasDerivAt_id p.2).smul_const (axis 0 : F)
      simpa only [id_eq, one_smul] using h.const_add (p.1 : F)
    have hγeq : γ = fun t : ℝ => (p.1 : F) + t • axis 0 :=
      funext fun t => splitL_symm_apply p.1 t
    exact hγeq.symm ▸ h
  have hyγ : γ p.2 = y := (splitL (m + 1)).symm_apply_apply y
  have hf' : HasFDerivAt f (fderiv ℝ f y) (γ p.2) :=
    hyγ.symm ▸ (hf.differentiable (by simp) y : DifferentiableAt ℝ f y).hasFDerivAt
  have hfγ := hf'.comp_hasDerivAt p.2 hγ
  have heγ : f ∘ γ = fun t => K (p.1, t) := by
    funext t
    change K (splitL (m + 1) ((splitL (m + 1)).symm (p.1, t))) = _
    rw [(splitL (m + 1)).apply_symm_apply]
  rw [heγ] at hfγ
  exact hfγ.deriv.symm

theorem exists_magnetic_normalization (D : ProductBoundaryChart (m + 1) M)
    {A : Form (m + 1) M} (hA : SmoothForm A) {B : X → ℂ} (hB : ContDiff ℝ ∞ B)
    {y₀ : F} (hy₀ : y₀ ∈ modelChartTarget D) (hface : y₀ 0 = 0)
    {U : Set F} (hU : IsOpen U) (hyU : y₀ ∈ U)
    (hEq : ∀ y ∈ U ∩ modelChartTarget D,
      B (splitL (m + 1) y) = modelChartMagneticWithin D A y 0) :
    ∃ (κ : M → ℂ) (W : Set F), ContMDiff J Cc ∞ κ ∧ (∀ x, κ x ≠ 0) ∧
      EqOn κ 1 ((J).boundary M) ∧ SmoothForm (magneticGaugeForm A κ) ∧
        IsOpen W ∧ y₀ ∈ W ∧ ∀ y ∈ W ∩ modelChartTarget D,
          modelChartMagneticWithin D (magneticGaugeForm A κ) y 0 = 0 := by
  let T := modelChartTarget D
  let K : X → ℂ := fun p => normalMagneticGauge 1 (fun t => B (p.1, t)) p.2
  let k : M → ℂ := K ∘ D.coord
  have hK : ContDiff ℝ ∞ K := contDiff_normalMagneticGauge contDiff_const hB
  have hk : ContMDiffOn J Cc ∞ k D.coord.source := hK.contMDiff.comp_contMDiffOn D.smooth
  have hKface (z : X) (hz : z.2 = 0) : K z = 1 := by
    change normalMagneticGauge 1 (fun t => B (z.1, t)) z.2 = 1
    rw [hz, normalMagneticGauge_zero]
  have hkface (x : M) (hx : x ∈ D.coord.source) (hb : x ∈ (J).boundary M) : k x = 1 :=
    hKface _ (productChart_height_zero_of_boundary D hx hb)
  let O : Set M := D.coord.source ∩ k ⁻¹' {v : ℂ | 0 < v.re}
  have hO : IsOpen O := hk.continuousOn.isOpen_inter_preimage D.open_source
    (isOpen_lt continuous_const Complex.continuous_re)
  let x₀ := modelChartInverse D y₀
  have hx₀ : x₀ ∈ D.coord.source := D.coord.map_target hy₀
  have hpx₀ : D.coord x₀ = splitL (m + 1) y₀ := D.coord.right_inv hy₀
  have hk₀ : k x₀ = 1 := by
    change K (D.coord x₀) = 1
    rw [hpx₀]
    exact hKface _ (hface : (splitL (m + 1) y₀).2 = 0)
  have hxO : x₀ ∈ O := ⟨hx₀, by simp [hk₀]⟩
  obtain ⟨χ, hχ, hχK, _, hχO, hχI⟩ :=
    (isCompact_singleton (x := x₀)).exists_contMDiff_one_nhds_tsupport_subset
      J hO (singleton_subset_iff.mpr hxO)
  let κ : M → ℂ := fun x => 1 + χ x • (k x - 1)
  have hkO : ContMDiffOn J Cc ∞ (fun x => k x - 1) O := (hk.mono inter_subset_left).sub contMDiffOn_const
  have hκ : ContMDiff J Cc ∞ κ := contMDiff_const.add (contMDiff_cutoff_smul hO hχ hχO hkO)
  have hsupp (x : M) (hx : x ∉ O) : χ x = 0 :=
    image_eq_zero_of_notMem_tsupport (fun he => hx (hχO he))
  have hκ0 (x : M) : κ x ≠ 0 := by
    by_cases hx : x ∈ O
    · have hpos : 0 < (k x).re := hx.2
      have hI := hχI x
      have hR : (κ x).re = (1 - χ x) + χ x * (k x).re := by
        simp only [κ, Complex.add_re, Complex.one_re, Complex.real_smul,
          Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.sub_re]
        ring
      apply Complex.ne_zero_of_re_pos
      rw [hR]
      by_cases hzero : χ x = 0
      · simp [hzero]
      · exact add_pos_of_nonneg_of_pos (sub_nonneg.mpr hI.2)
          (mul_pos (lt_of_le_of_ne hI.1 (Ne.symm hzero)) hpos)
    · simp [κ, hsupp x hx]
  have hκB : EqOn κ 1 ((J).boundary M) := by
    intro x hx
    by_cases ho : x ∈ O
    · simp [κ, hkface x ho.1 hx]
    · simp [κ, hsupp x ho]
  have hχx : ∀ᶠ z in 𝓝 x₀, χ z = 1 := by simpa only [nhdsSet_singleton] using hχK
  have hκx : κ =ᶠ[𝓝 x₀] k := by
    filter_upwards [hχx] with x hx
    simp [κ, hx]
  obtain ⟨G, hGe, hGo, hxG⟩ := mem_nhds_iff.mp hκx
  have hpre : (modelChartInverse D) ⁻¹' G ∈ 𝓝[T] y₀ :=
    ((modelChartInverse_contMDiffOn D).continuousOn y₀ hy₀).preimage_mem_nhdsWithin
      (hGo.mem_nhds hxG)
  obtain ⟨L, hL, hLT⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp hpre
  obtain ⟨L₀, hL₀, hL₀o, hyL₀⟩ := mem_nhds_iff.mp hL
  let W := L₀ ∩ U
  have hW : IsOpen W := hL₀o.inter hU
  have hW_eq : EqOn (κ ∘ modelChartInverse D) (K ∘ splitL (m + 1)) (W ∩ T) := by
    intro y hy
    have hxG' : modelChartInverse D y ∈ G := hLT ⟨hL₀ hy.1.1, hy.2⟩
    change κ (modelChartInverse D y) = K (splitL (m + 1) y)
    rw [hGe hxG']
    change K (D.coord (D.coord.symm (splitL (m + 1) y))) = _
    rw [D.coord.right_inv (show splitL (m + 1) y ∈ D.coord.target from hy.2)]
  refine ⟨κ, W, hκ, hκ0, hκB, smoothForm_magneticGaugeForm hA hκ hκ0,
    hW, ⟨hyL₀, hyU⟩, ?_⟩
  intro y hy
  have he : κ ∘ modelChartInverse D =ᶠ[𝓝[T] y] K ∘ splitL (m + 1) :=
    mem_of_superset (inter_mem (mem_nhdsWithin_of_mem_nhds (hW.mem_nhds hy.1))
      self_mem_nhdsWithin) (fun z hz => hW_eq hz)
  have hder := native_scalar_normal_deriv D hκ hK hy.2 he
  have hval : κ (modelChartInverse D y) = K (splitL (m + 1) y) := hW_eq hy
  have hA₀ : modelChartMagneticWithin D (magneticGaugeForm A κ) y 0 =
      modelChartMagneticWithin D A y 0 - Complex.I * (κ (modelChartInverse D y))⁻¹ *
        modelChartMagneticWithin D (dform κ) y 0 := by rfl
  rw [hA₀, hval, ← hEq y ⟨hy.1.2, hy.2⟩, hder]
  exact normalMagneticGauge_cancels (χ := 1)
    (hB.continuous.comp (continuous_const.prodMk continuous_id')) (Eventually.of_forall fun _ => rfl)

end LocalCalderon.GlobalN1
