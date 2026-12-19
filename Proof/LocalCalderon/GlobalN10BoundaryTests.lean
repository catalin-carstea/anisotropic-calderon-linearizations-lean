module

public import Proof.LocalCalderon.GlobalN10BoundaryUCP
import Proof.LocalCalderon.GlobalT14BoundaryTests
import Proof.LocalCalderon.GlobalG6Chart
import Proof.LocalCalderon.GlobalT1SplitAux
import Proof.LocalCalderon.GlobalT1FormTrans
import Mathlib

/-! # N8: the magnetic boundary identity in a preferred chart -/

@[expose] public section
noncomputable section
namespace LocalCalderon.Global.N10

open Set MeasureTheory Filter
open scoped ContDiff Manifold Topology

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

variable {m : ℕ} {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace (m + 1)) M] [IsManifold (𝓡∂ (m + 1)) ∞ M]
  [MeasurableSpace M] [BorelSpace M]

local notation "J" => 𝓡∂ (m + 1)
local notation "Cc" => 𝓘(ℝ, ℂ)

theorem magnetic_greenPair_pull_half {g : Metric (m + 1) M} {μ : Measure M} (hμ : MetricVolume g μ)
    (p : M) (w : M → ℂ) (Dw A : Form (m + 1) M) (q : M → ℂ) {φ : E (m + 1) → ℂ}
    (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ)
    (hs : tsupport φ ∩ range J ⊆ (extChartAt J p).target) :
    greenPair g μ A q w Dw (SmoothDens.pull p φ) =
      ∫ y in (extChartAt J p).target,
        chartPair (coeff g p)
          (fun y i => A ((extChartAt J p).symm y) (frame p y i))
          (q ∘ (extChartAt J p).symm) (w ∘ (extChartAt J p).symm)
          (fun i y => Dw ((extChartAt J p).symm y) (frame p y i)) φ y := by
  let e := extChartAt J p
  let v := SmoothDens.pull p φ
  let α : Form (m + 1) M := fun x => Dw x + (Complex.I * w x) • A x
  let β : Form (m + 1) M := fun x => dform v x - (Complex.I * v x) • A x
  let I (x : M) : ℂ := (∑ i, ∑ j, (((gram g x)⁻¹ i j : ℝ) : ℂ) *
    α x (basisAt x i) * β x (basisAt x j)) + q x * w x * v x
  have hdef : greenPair g μ A q w Dw v = ∫ x, I x ∂μ := by
    unfold greenPair I α β dform
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    apply congrArg (fun z : ℂ => z + q x * w x * v x)
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    change _ = _ * (Dw x (basisAt x i) + (Complex.I * w x) * A x (basisAt x i)) *
      ((show ℂ from mfderiv J Cc v x (basisAt x j)) - (Complex.I * v x) * A x (basisAt x j))
    ring
  rw [hdef, hμ.integral_chart p]
  · refine setIntegral_congr_fun (measurableSet_extChartAt_target p) fun y hy => ?_
    let x := e.symm y
    have hxs : x ∈ e.source := e.map_target hy
    have hex : e x = y := e.right_inv hy
    have hv : v x = φ y := (SmoothDens.pull_apply_of_mem p φ hxs).trans (congrArg φ hex)
    have hdv (j : Fin (m + 1)) : dform v x (frame p y j) = fderiv ℝ φ y (axis j) := by
      have h := SmoothDens.dform_pull_fr (M := M) p hφ hxs j
      change dform v x (frame p (e x) j) = fderiv ℝ φ (e x) (axis j) at h
      rwa [hex] at h
    change (Real.sqrt (coeff g p y).det) • I x = _
    have hcon := gram_contraction_eq_coeff g p hy (α x) (β x)
    change (∑ i, ∑ j, (((gram g x)⁻¹ i j : ℝ) : ℂ) *
      α x (basisAt x i) * β x (basisAt x j)) = _ at hcon
    unfold I
    rw [hcon]
    simp only [Complex.real_smul, mul_add, Finset.mul_sum, chartPair]
    congr 1
    · refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      have hb : β x (frame p y j) = fderiv ℝ φ y (axis j) -
          (Complex.I * φ y) * A x (frame p y j) := by
        change dform v x (frame p y j) - (Complex.I * v x) * A x (frame p y j) = _
        rw [hdv, hv]
      have ha : α x (frame p y i) = Dw x (frame p y i) + (Complex.I * w x) * A x (frame p y i) := rfl
      rw [ha, hb]
      simp only [Thm21.Dg, Thm21.Jg, Matrix.smul_apply, smul_eq_mul, Complex.ofReal_mul,
        Function.comp_apply]
      change _ = _
      ring
    · simp only [Thm21.Jg, Function.comp_apply, hv]
      change _ = _
      ring
  · intro x hx
    have hnv : x ∉ tsupport v := fun h => by
      obtain ⟨y, hy, rfl⟩ := tsupport_pull_half p hc hs h
      exact hx (e.map_target (hs hy))
    have hvx : v x = 0 := image_eq_zero_of_notMem_tsupport hnv
    have hd : dform (n := m + 1) v x = 0 := by
      have hev : v =ᶠ[𝓝 x] fun _ => (0 : ℂ) := notMem_tsupport_iff_eventuallyEq.mp hnv
      unfold dform
      rw [Filter.EventuallyEq.mfderiv_eq (I := J) (I' := Cc) hev]
      have h : mfderiv J Cc (fun _ : M => (0 : ℂ)) x = 0 := mfderiv_const
      rw [h]
      rfl
    simp [I, β, hvx, hd]

theorem magnetic_chart_flux_of_supported {g : Metric (m + 1) M} {μ : Measure M}
    (hμ : MetricVolume g μ) {Γ : Set M} (p : M) (w : M → ℂ) (Dw : Form (m + 1) M)
    (A : Form (m + 1) M) (q : M → ℂ)
    {O : Set (E (m + 1))} (_hO : IsOpen O)
    (hsub : O ∩ range J ⊆ interior (extChartAt J p).target ∪
      ((extChartAt J p).target ∩ (extChartAt J p).symm ⁻¹' Γ))
    (hflux : ∀ v, TestTrace (m + 1) Γ v → greenPair g μ A q w Dw v = 0)
    {φ : E (m + 1) → ℂ} (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ)
    (hs : tsupport φ ⊆ O) :
    ∫ y in O ∩ range J,
      chartPair (coeff g p) (fun y i => A ((extChartAt J p).symm y) (frame p y i))
        (q ∘ (extChartAt J p).symm) (w ∘ (extChartAt J p).symm)
        (fun i y => Dw ((extChartAt J p).symm y) (frame p y i)) φ y = 0 := by
  let e := extChartAt J p
  have hT : O ∩ range J ⊆ e.target := hsub.trans (union_subset interior_subset inter_subset_left)
  have hst : tsupport φ ∩ range J ⊆ e.target := (inter_subset_inter_left _ hs).trans hT
  have htest : TestTrace (m + 1) Γ (SmoothDens.pull p φ) := by
    refine ⟨contMDiff_pull_half p hφ hc hst, ?_⟩
    intro x hx
    have hxt := tsupport_comp_subset_preimage (SmoothDens.pull p φ) continuous_subtypeVal hx
    obtain ⟨y, hy, he⟩ := tsupport_pull_half p hc hst hxt
    have hyT := hst hy
    rcases hsub ⟨hs hy.1, hy.2⟩ with hyI | hyΓ
    · have hxi := (T1Form.isInteriorPoint_iff_chart p (e.map_target hyT)).2
        (by rwa [e.right_inv hyT])
      have hn := x.2
      rw [← he, ← ModelWithCorners.compl_interior] at hn
      exact False.elim (hn hxi)
    · simpa only [mem_preimage, he] using hyΓ.2
  have h := hflux _ htest
  rw [magnetic_greenPair_pull_half hμ p w Dw A q hφ hc hst] at h
  rw [← h, setIntegral_eq_of_subset_of_forall_sdiff_eq_zero
    (measurableSet_extChartAt_target p) hT]
  intro y hy
  have hyR := extChartAt_target_subset_range p hy.1
  have hyφ : y ∉ tsupport φ := fun hyφ => hy.2 ⟨hs hyφ, hyR⟩
  have hd : fderiv ℝ φ y = 0 := by
    have he : φ =ᶠ[𝓝 y] fun _ => (0 : ℂ) := notMem_tsupport_iff_eventuallyEq.mp hyφ
    rw [he.fderiv_eq]
    exact congrFun (fderiv_const (𝕜 := ℝ) (E := E (m + 1)) (0 : ℂ)) y
  simp [chartPair, hd, image_eq_zero_of_notMem_tsupport hyφ]

end LocalCalderon.Global.N10
