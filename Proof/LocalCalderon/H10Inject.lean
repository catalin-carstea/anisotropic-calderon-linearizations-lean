module

public import Proof.LocalCalderon.H10Forward
import Mathlib

/-! # Injectivity of the value map on `H`

An element of `H` with vanishing value component vanishes: its weak chart derivatives are the
derivatives of the zero function. -/

@[expose] public section
noncomputable section
set_option linter.unusedSectionVars false
namespace LocalCalderon
open Set MeasureTheory Filter
open scoped ContDiff Manifold Topology ENNReal

variable {m : ℕ} {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace (m + 1)) M] [IsManifold (𝓡∂ (m + 1)) ∞ M]
  [MeasurableSpace M] [BorelSpace M] [T2Space M]

local notation "J" => 𝓡∂ (m + 1)

theorem ae_mem_interior_target (p : M) :
    ∀ᵐ y ∂(volume.restrict (extChartAt J p).target), y ∈ interior (extChartAt J p).target := by
  have hTm : MeasurableSet (extChartAt J p).target := measurableSet_extChartAt_target (n := m + 1) p
  obtain ⟨O, hO, hT⟩ := extChartAt_target_eq_inter (m := m) (M := M) p
  filter_upwards [ae_pos_of_subset_range hTm (extChartAt_target_subset_range p),
    ae_restrict_mem hTm] with y hy0 hyT
  rw [hT] at hyT ⊢
  refine interior_maximal (t := O ∩ {y : E (m + 1) | 0 < y 0}) ?_ ?_ ⟨hyT.1, hy0⟩
  · intro z hz
    refine ⟨hz.1, ?_⟩
    rw [range_modelWithCornersEuclideanHalfSpace]; exact le_of_lt (show 0 < z 0 from hz.2)
  · exact hO.inter (isOpen_lt continuous_const
      (EuclideanSpace.proj (0 : Fin (m + 1)) : E (m + 1) →L[ℝ] ℝ).continuous)

/-- A weak derivative of an a.e. zero function vanishes a.e. on the interior. -/
theorem ae_eq_zero_of_weak_of_ae_zero {U : Set (E (m + 1))} {u d : E (m + 1) → ℂ} (i : Fin (m + 1))
    (hU : MeasurableSet U) (hu : ∀ᵐ y ∂(volume.restrict U), u y = 0)
    (hw : TauCeti.HasWeakLineDerivOn volume ⟨interior U, isOpen_interior⟩ u d (axis i)) :
    ∀ᵐ y ∂(volume : Measure (E (m + 1))), y ∈ interior U → d y = 0 := by
  rw [TauCeti.hasWeakLineDerivOn_iff_testFunction] at hw
  obtain ⟨-, -, hloc, hid⟩ := hw
  refine isOpen_interior.ae_eq_zero_of_integral_contDiff_smul_eq_zero hloc
    fun φ hφ hφc hφs => ?_
  have h := hid ⟨φ, hφ, hφc, hφs⟩
  rw [← neg_eq_zero]
  change _ = -∫ x, φ x • d x at h
  rw [← h]
  refine integral_eq_zero_of_ae ?_
  have hu' := (ae_restrict_iff' hU).1 hu
  filter_upwards [hu'] with y hy
  by_cases hyK : y ∈ tsupport φ
  · have : y ∈ U := interior_subset (hφs hyK)
    change lineDeriv ℝ φ y (axis i) • u y = 0
    rw [hy this, smul_zero]
  · have h0 : fderiv ℝ φ y = 0 :=
      Function.notMem_support.1 fun h => hyK (support_fderiv_subset ℝ h)
    change lineDeriv ℝ φ y (axis i) • u y = 0
    rw [((hφ.differentiable (by simp)) y).lineDeriv_eq_fderiv, h0]
    simp

namespace FinAtlas

variable (𝒜 : FinAtlas (m + 1) M) {μ : Measure M} [IsFiniteMeasure μ]

/-- **Injectivity of the value map on `H`.** -/
theorem eq_zero_of_mem_H {g : Metric (m + 1) M} (hμ : MetricVolume g μ) {Λ : ℝ}
    (hΛ : ∀ x i j, |𝒜.Gm g x i j| ≤ Λ) {a : Lp (Jet (m + 1)) 2 μ} (ha : a ∈ 𝒜.H μ)
    (h0 : uOf a =ᵐ[μ] 0) : a = 0 := by
  have hH := 𝒜.h1Zero_of_mem_H hμ hΛ ha
  have hchart : ∀ p : M, ∀ᵐ x ∂μ, x ∈ (extChartAt J p).source → 𝒜.DuOf a x = 0 := by
    intro p
    set e := extChartAt J p with he
    have hTm : MeasurableSet e.target := measurableSet_extChartAt_target (n := m + 1) p
    have hSm : MeasurableSet e.source := measurableSet_extChartAt_source (n := m + 1) p
    obtain ⟨-, hd, -⟩ := hH p
    have hu0 : ∀ᵐ y ∂(volume.restrict e.target), uOf a (e.symm y) = 0 :=
      (hμ.ae_iff_chart p (fun x => uOf a x = 0)).1 (ae_restrict_of_ae h0)
    have hdi : ∀ i, ∀ᵐ y ∂(volume.restrict e.target),
        𝒜.DuOf a (e.symm y) (frame p y i) = 0 := by
      intro i
      have h := ae_eq_zero_of_weak_of_ae_zero i hTm hu0 (hd i).2
      filter_upwards [ae_restrict_of_ae h, ae_mem_interior_target p] with y h1 h2 using h1 h2
    have hall : ∀ᵐ y ∂(volume.restrict e.target), 𝒜.DuOf a (e.symm y) = 0 := by
      filter_upwards [ae_all_iff.2 hdi, ae_restrict_mem hTm] with y hy hyT
      have hx : e.symm y ∈ e.source := e.map_target hyT
      have hfr : ∀ i, fr p (e.symm y) i = frame p y i := by
        intro i
        show frame p (e (e.symm y)) i = frame p y i
        rw [e.right_inv hyT]
      rw [← recon_self p hx (𝒜.DuOf a (e.symm y))]
      ext w
      rw [recon_apply]
      simp [hfr, hy]
    exact (ae_restrict_iff' hSm).1 ((hμ.ae_iff_chart p (fun x => 𝒜.DuOf a x = 0)).2 hall)
  have hall : ∀ᵐ x ∂μ, ∀ b : Fin 𝒜.N, x ∈ (extChartAt J (𝒜.pt b)).source → 𝒜.DuOf a x = 0 :=
    ae_all_iff.2 fun b => hchart (𝒜.pt b)
  rw [Lp.eq_zero_iff_ae_eq_zero]
  filter_upwards [hall, h0] with x hx hx0
  have hD : 𝒜.DuOf a x = 0 := hx (𝒜.idx x) (𝒜.sel_source x)
  show a x = 0
  ext o
  cases o with
  | none => exact hx0
  | some j =>
    have : a x (some j) = 𝒜.DuOf a x (fr (𝒜.sel x) x j) :=
      (recon_fr _ (𝒜.sel_source x) (fun j => a x (some j)) j).symm
    rw [this, hD]
    rfl

end FinAtlas

end LocalCalderon
