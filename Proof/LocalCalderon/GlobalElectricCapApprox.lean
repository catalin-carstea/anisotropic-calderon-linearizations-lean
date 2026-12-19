module

public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Analysis.Complex.Basic
public import Proof.LocalCalderon.SmoothDensity
public import Proof.LocalCalderon.GlobalDefs
import Proof.LocalCalderon.TransportChart
import Proof.LocalCalderon.TransportBridge
import Proof.LocalCalderon.GlobalG6Main
import Proof.LocalCalderon.H10Compact
import Proof.LocalCalderon.Rellich
import Proof.LocalCalderon.GlobalG9
public import Proof.LocalCalderon.GlobalG9Ibp
import TauCeti.Analysis.Sobolev.Mollification.GraphNorm
import TauCeti.Analysis.Sobolev.WeakDeriv.Local
import TauCeti.Geometry.Manifold.PartitionOfUnity.Compact
import Proof.LocalCalderon.GlobalG9Glue
import Proof.LocalCalderon.GlobalT1DivGlue
import TauCeti.Analysis.Sobolev.WeakDeriv.IntegrationByParts
import Proof.LocalCalderon.DirichletFredholm
import Mathlib.MeasureTheory.SpecificCodomains.WithLp
import Mathlib

/-! # E2: admissible smooth-trace approximation

The interior-supported approximation retains support in the existing SmoothDensity
construction. For lifts near the attachment, half-space reflection and smooth graph
approximation give convergence in first-order energy. In the finite-atlas jet space, the
Fredholm compatibility map corrects those lifts, and the closed-range estimate controls
the zero-trace correction. Local boundary regularity restores H2Trace to the corrected
weak solutions.
-/

@[expose] public section

open Set Filter
open scoped Topology

namespace LocalCalderon.Global.ElectricCap
set_option linter.unusedSectionVars false

/-- Correct a sequence in the smooth trace subspace by a continuous finite-dimensional
lifting of its compatibility defects. -/
theorem exists_compatible_approximants
    {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    [NormedAddCommGroup Y] [NormedSpace ℂ Y] [FiniteDimensional ℂ Y]
    (D : Submodule ℂ X) (P : X →L[ℂ] Y) {x : X}
    (hx : P x = 0) (a : ℕ → X) (ha : ∀ k, a k ∈ D)
    (hal : Tendsto a atTop (𝓝 x)) :
    ∃ b : ℕ → X, (∀ k, b k ∈ D ∧ P (b k) = 0) ∧ Tendsto b atTop (𝓝 x) := by
  let P₀ := P.comp D.subtypeL
  let Q := P₀.rangeRestrict
  obtain ⟨R, hR⟩ := Q.exists_rightInverse_of_surjective (by simp [Q])
  let defect (k : ℕ) := Q ⟨a k, ha k⟩
  have hd : Tendsto defect atTop (𝓝 0) := by
    apply tendsto_subtype_rng.2
    change Tendsto (P ∘ a) atTop (𝓝 0)
    simpa [defect, Q, P₀, hx] using P.continuous.continuousAt.tendsto.comp hal
  let correction (k : ℕ) := ((R (defect k) : D) : X)
  have hc : Tendsto correction atTop (𝓝 0) := by
    change Tendsto ((D.subtypeL.comp R) ∘ defect) atTop (𝓝 0)
    simpa [correction] using
      (D.subtypeL.comp R).continuous.continuousAt.tendsto.comp hd
  refine ⟨fun k => a k - correction k, fun k => ⟨D.sub_mem (ha k) (R (defect k)).property, ?_⟩,
    by simpa using hal.sub hc⟩
  rw [map_sub, sub_eq_zero]
  have he : Q (R (defect k)) = defect k :=
    DFunLike.congr_fun hR (defect k)
  exact (congrArg Subtype.val he).symm

#print axioms exists_compatible_approximants

end LocalCalderon.Global.ElectricCap

@[expose] public section
noncomputable section
namespace LocalCalderon.SmoothDens
set_option linter.unusedSectionVars false
open Set MeasureTheory Filter TopologicalSpace
open scoped ContDiff Topology ENNReal Manifold

variable {m : ℕ} {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace (m + 1)) M] [IsManifold (𝓡∂ (m + 1)) ∞ M]
  [MeasurableSpace M] [BorelSpace M] [CompactSpace M]
local notation "J" => 𝓡∂ (m + 1)

private theorem interior_pull_tsupport (p : M) {φ : E (m + 1) → ℂ} (hcφ : HasCompactSupport φ)
    (hs : tsupport φ ⊆ (extChartAt J p).target) (hpos : ∀ y ∈ tsupport φ, 0 < y 0) :
    tsupport (pull p φ) ⊆ (J).interior M := by
  let e := extChartAt J p
  have hc := hcφ.image_of_continuousOn
    ((continuousOn_extChartAt_symm (I := J) p).mono hs)
  refine (closure_minimal (fun x hx => by
    by_contra hn
    exact hx (pull_eq_zero p hn)) hc.isClosed).trans ?_
  rintro x ⟨y, hy, rfl⟩
  apply (isInteriorPoint_iff_chart p (e.map_target (hs hy))).2
  change 0 < e (e.symm y) 0
  rw [e.right_inv (hs hy)]
  exact hpos y hy

/- The existing smooth density construction with the chart support retained. -/
private def SupportedApprox (g : Metric (m + 1) M) (μ : Measure M) (S : Set M) (P : M → ℂ) (DP : Form (m + 1) M) : Prop :=
  ∃ v : ℕ → M → ℂ, (∀ k, ContMDiff J 𝓘(ℝ, ℂ) ∞ (v k) ∧ tsupport (v k) ⊆ S) ∧
    ∃ H : ℕ → M → ℝ≥0∞, (∀ k, AEMeasurable (H k) μ) ∧
      (∀ k x, ENNReal.ofReal (‖v k x - P x‖ ^ 2 +
        formNormSq g (fun x => dform (n := m + 1) (v k) x - DP x) x) ≤ H k x) ∧
      Tendsto (fun k => ∫⁻ x, H k x ∂μ) atTop (𝓝 0)

private theorem interior_approx_piece {g : Metric (m + 1) M} {μ : Measure M} (hμ : MetricVolume g μ)
    {u : M → ℂ} {Du : Form (m + 1) M} (hu : H1Zero u Du) (p : M)
    {χ : M → ℝ} (hχ : ContMDiff J 𝓘(ℝ, ℝ) ∞ χ) (hχs : tsupport χ ⊆ (extChartAt J p).source) :
    SupportedApprox g μ ((J).interior M) (fun x => (χ x : ℂ) * u x)
      (fun x => (χ x : ℂ) • Du x + u x • dform (n := m + 1) (fun x => (χ x : ℂ)) x) := by
  set e := extChartAt J p with he
  obtain ⟨O, hO, hOT⟩ := extChartAt_target_eq_inter (m := m) (M := M) p
  obtain ⟨hwL, hd, hz⟩ := hu p
  set w : E (m + 1) → ℂ := fun y => u (e.symm y) with hw
  set d : Fin (m + 1) → E (m + 1) → ℂ := fun i y => Du (e.symm y) (frame p y i) with hdd
  have hwL' : LocalL2 (O ∩ range J) w := by rw [← hOT]; exact hwL
  have hdL : ∀ i, LocalL2 (O ∩ range J) (d i) := fun i => by rw [← hOT]; exact (hd i).1
  have hby : ∀ i, ByParts (O ∩ range J) i w (d i) := by
    intro i
    rw [← hOT]
    by_cases hi : i = 0
    · subst hi; exact hz
    · exact byParts_tangential ⟨O, hO, hOT⟩ hi hwL ((hd i).1) (hd i).2
  have hχC : ContMDiff J 𝓘(ℝ, ℂ) ∞ (fun x => (χ x : ℂ)) :=
    (Complex.ofRealCLM.contDiff.contMDiff).comp hχ
  set ρ : E (m + 1) → ℂ := fun y => ((χ (e.symm y) : ℝ) : ℂ) with hρdef
  have hρ : ContDiffOn ℝ ∞ ρ (O ∩ range J) := by
    rw [← hOT]; exact contDiffOn_comp_symm hχC p
  have hKc : IsCompact (tsupport χ) := (isClosed_tsupport χ).isCompact
  set K : Set (E (m + 1)) := e '' tsupport χ with hKdef
  have hKcomp : IsCompact K := hKc.image_of_continuousOn ((continuousOn_extChartAt p).mono hχs)
  have hKT : K ⊆ e.target := by
    rintro _ ⟨x, hx, rfl⟩; exact e.map_source (hχs hx)
  have hKT' : K ⊆ O ∩ range J := by rw [← hOT]; exact hKT
  have hρK : ∀ y ∈ O ∩ range J, y ∉ K → ρ y = 0 := by
    intro y hy hyK
    have hyT : y ∈ e.target := by rw [hOT]; exact hy
    have hxt : e.symm y ∉ tsupport χ := fun h => hyK ⟨_, h, e.right_inv hyT⟩
    simp [hρdef, image_eq_zero_of_notMem_tsupport hxt]
  obtain ⟨hfL, hgL, hfK, hgK, hweak⟩ := chart_localize hO hwL' hdL hby hρ hKcomp hKT' hρK
  set f : E (m + 1) → ℂ := (O ∩ range J).indicator (fun y => ρ y * w y) with hfdef
  set gg : Fin (m + 1) → E (m + 1) → ℂ := fun i =>
    (O ∩ range J).indicator (fun y => ρ y * d i y + dpart i ρ y * w y) with hggdef
  obtain ⟨δ, hδ, hcth⟩ := hKcomp.exists_cthickening_subset_open hO (fun y hy => (hKT' hy).1)
  set Kt : Set (E (m + 1)) := Metric.cthickening δ K ∩ range J with hKtdef
  have hKtc : IsCompact Kt := hKcomp.cthickening.inter_right (𝓡∂ (m + 1)).isClosed_range
  have hKtT : Kt ⊆ e.target := by
    intro y hy; rw [hOT]; exact ⟨hcth hy.1, hy.2⟩
  have hK0 : ∀ y ∈ K, 0 ≤ y 0 := fun y hy => mem_range_iff.1 (hKT' hy).2
  have hex : ∀ k : ℕ, ∃ φ : E (m + 1) → ℂ, ContDiff ℝ ∞ φ ∧ HasCompactSupport φ ∧
      tsupport φ ⊆ Metric.thickening δ K ∩ {y | 0 < y 0} ∧
      eLpNorm (φ - f) 2 volume < ENNReal.ofReal (1 / ((k : ℝ) + 1)) ∧
      ∀ i, eLpNorm (fun y => fderiv ℝ φ y (axis i) - gg i y) 2 volume <
        ENNReal.ofReal (1 / ((k : ℝ) + 1)) := fun k =>
    approx_whole hKcomp hK0 Metric.isOpen_thickening (Metric.self_subset_thickening hδ K)
      hfL hgL hfK hgK hweak (by positivity)
  choose φ hφ hφc hφs hφ0 hφ1 using hex
  have hφpos : ∀ k, ∀ y ∈ tsupport (φ k), 0 < y 0 := fun k y hy => (hφs k hy).2
  have hφKt : ∀ k, tsupport (φ k) ⊆ Kt := fun k y hy =>
    ⟨Metric.thickening_subset_cthickening _ _ (hφs k hy).1, mem_range_iff.2 (hφpos k y hy).le⟩
  have hφT : ∀ k, tsupport (φ k) ⊆ e.target := fun k => (hφKt k).trans hKtT
  obtain ⟨Λ, hΛ1, m₀, hm₀, hb⟩ := exists_chart_bounds g p hKtc hKtT
  have hΛ0 : 0 ≤ Λ := by linarith
  set C₁ : ℝ := 1 + ((m + 1 : ℕ) : ℝ) * Λ with hC₁
  have hC₁0 : 0 ≤ C₁ := by positivity
  have hKKt : K ⊆ Kt := fun y hy => ⟨Metric.self_subset_cthickening _ hy, (hKT' hy).2⟩
  set Hch : ℕ → E (m + 1) → ℝ≥0∞ := fun k y => ENNReal.ofReal (C₁ * (‖φ k y - f y‖ ^ 2 +
    ∑ i, ‖fderiv ℝ (φ k) y (axis i) - gg i y‖ ^ 2)) with hHch
  have hfm : AEStronglyMeasurable f volume := hfL.aestronglyMeasurable
  have hgm : ∀ i, AEStronglyMeasurable (gg i) volume := fun i => (hgL i).aestronglyMeasurable
  have hHm : ∀ k, AEMeasurable (Hch k) volume := by
    intro k
    have h1 : AEMeasurable (fun y => ‖φ k y - f y‖) volume :=
      (((hφ k).continuous.aestronglyMeasurable.sub hfm).norm).aemeasurable
    have h2 : ∀ i, AEMeasurable (fun y => ‖fderiv ℝ (φ k) y (axis i) - gg i y‖) volume := fun i =>
      ((((hφ k).continuous_fderiv (by simp)).clm_apply continuous_const).aestronglyMeasurable.sub
        (hgm i)).norm.aemeasurable
    have h3 : AEMeasurable (fun y => C₁ * (‖φ k y - f y‖ ^ 2 +
        ∑ i, ‖fderiv ℝ (φ k) y (axis i) - gg i y‖ ^ 2)) volume :=
      ((h1.pow_const 2).add (Finset.aemeasurable_fun_sum _ fun i _ => (h2 i).pow_const 2)).const_mul _
    exact ENNReal.measurable_ofReal.comp_aemeasurable h3
  refine ⟨fun k => pull p (φ k), fun k => ⟨contMDiff_pull p (hφ k) (hφc k) (hφT k),
    interior_pull_tsupport p (hφc k) (hφT k) (hφpos k)⟩,
    fun k => ((e.symm '' Kt).indicator fun x => Hch k (e x)),
    fun k => (lintegral_chart_upper hμ p hKtc hKtT (fun y hy => (hb y hy).2.2) (hHm k)).1,
    ?_, ?_⟩
  · intro k x
    dsimp only
    by_cases hx : x ∈ e.symm '' Kt
    · rw [Set.indicator_of_mem hx]
      obtain ⟨y, hy, rfl⟩ := hx
      have hyT : y ∈ e.target := hKtT hy
      have hyO : y ∈ O ∩ range J := by rw [← hOT]; exact hyT
      have := energy_pt_in g p u Du (hφ k) hyT (fun i j => ((hb y hy).1 i j).2) (χ := χ)
      have hfy : f y = ρ y * w y := by simp [hfdef, Set.indicator_of_mem hyO]
      have hgy : ∀ i, gg i y = ρ y * d i y + dpart i ρ y * w y := fun i => by
        simp [hggdef, Set.indicator_of_mem hyO]
      have hr : e (e.symm y) = y := e.right_inv hyT
      simp only [hHch, hr, hfy, hgy]
      refine ENNReal.ofReal_le_ofReal ?_
      exact this
    · rw [Set.indicator_of_notMem hx]
      have hxφ : x ∉ e.symm '' tsupport (φ k) := fun h => hx (Set.image_mono (hφKt k) h)
      have hxχ : x ∉ tsupport χ := fun h => hx ⟨e x, hKKt ⟨x, h, rfl⟩, e.left_inv (hχs h)⟩
      rw [energy_pt_out g p u Du (hφc k) (hφT k) hxφ hxχ]
      simp
  · have hε : Tendsto (fun k : ℕ => ENNReal.ofReal (1 / ((k : ℝ) + 1))) atTop (𝓝 0) := by
      rw [← ENNReal.ofReal_zero]
      exact ENNReal.tendsto_ofReal tendsto_one_div_add_atTop_nhds_zero_nat
    have hlim : Tendsto (fun k : ℕ => ENNReal.ofReal Λ * (ENNReal.ofReal C₁ *
        ((1 + ((m + 1 : ℕ) : ℝ≥0∞)) * ENNReal.ofReal (1 / ((k : ℝ) + 1)) ^ 2))) atTop (𝓝 0) := by
      have h2 : Tendsto (fun k : ℕ => ENNReal.ofReal (1 / ((k : ℝ) + 1)) ^ 2) atTop (𝓝 0) := by
        have h := ((ENNReal.continuous_pow 2).tendsto 0).comp hε
        simp only [Function.comp_def, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow] at h
        exact h
      have h3 := ENNReal.Tendsto.const_mul h2 (a := (1 + ((m + 1 : ℕ) : ℝ≥0∞)))
        (Or.inr (by simp))
      have h4 := ENNReal.Tendsto.const_mul h3 (a := ENNReal.ofReal C₁) (Or.inr (by simp))
      have h5 := ENNReal.Tendsto.const_mul h4 (a := ENNReal.ofReal Λ) (Or.inr (by simp))
      simpa using h5
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim (fun _ => bot_le) ?_
    intro k
    have hup := (lintegral_chart_upper hμ p hKtc hKtT (fun y hy => (hb y hy).2.2) (hHm k)).2
    refine hup.trans ?_
    refine mul_le_mul' le_rfl ?_
    refine (setLIntegral_le_lintegral _ _).trans ?_
    refine (lintegral_energy_chart hC₁0 (a := fun y => φ k y - f y)
      (b := fun i y => fderiv ℝ (φ k) y (axis i) - gg i y)
      (((hφ k).continuous.aestronglyMeasurable.sub hfm))
      (fun i => (((hφ k).continuous_fderiv (by simp)).clm_apply
        continuous_const).aestronglyMeasurable.sub (hgm i))).trans ?_
    refine mul_le_mul' le_rfl ?_
    have hA : eLpNorm (fun y => φ k y - f y) 2 volume ^ 2 ≤
        ENNReal.ofReal (1 / ((k : ℝ) + 1)) ^ 2 := pow_le_pow_left (hφ0 k).le 2
    have hB : ∑ i, eLpNorm (fun y => fderiv ℝ (φ k) y (axis i) - gg i y) 2 volume ^ 2 ≤
        ∑ _i : Fin (m + 1), ENNReal.ofReal (1 / ((k : ℝ) + 1)) ^ 2 :=
      Finset.sum_le_sum fun i _ => pow_le_pow_left (hφ1 k i).le 2
    calc _ ≤ ENNReal.ofReal (1 / ((k : ℝ) + 1)) ^ 2 +
          ∑ _i : Fin (m + 1), ENNReal.ofReal (1 / ((k : ℝ) + 1)) ^ 2 := add_le_add hA hB
      _ = _ := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, add_mul, one_mul]


private theorem supported_approx_zero (g : Metric (m + 1) M) (μ : Measure M) (S : Set M) :
    SupportedApprox g μ S (fun _ => 0) (fun _ => 0) := by
  refine ⟨fun _ => 0, fun _ => ⟨contMDiff_const, by simp⟩, fun _ _ => 0,
    fun _ => aemeasurable_const, fun k x => ?_, by simp⟩
  have h : fns g x (0 : TangentSpace J x →L[ℝ] ℂ) = 0 := by
    unfold fns
    apply Finset.sum_eq_zero
    intro i _
    apply Finset.sum_eq_zero
    intro j _
    have e : ∀ k : Fin (m + 1), (0 : TangentSpace J x →L[ℝ] ℂ) (axis k) = 0 := fun k => rfl
    rw [e i, e j]; simp
  have hz : dform (n := m + 1) (fun _ : M => (0 : ℂ)) x = 0 := by
    unfold dform; exact mfderiv_const
  show ENNReal.ofReal (‖(0 : ℂ) - 0‖ ^ 2 + fns g x (dform (n := m + 1) (fun _ : M => (0 : ℂ)) x - 0))
    ≤ 0
  rw [hz, sub_self (0 : TangentSpace J x →L[ℝ] ℂ), h]
  simp

private theorem supported_approx_add {S : Set M} {g : Metric (m + 1) M} {μ : Measure M} {P₁ P₂ : M → ℂ}
    {D₁ D₂ : Form (m + 1) M} (h₁ : SupportedApprox g μ S P₁ D₁) (h₂ : SupportedApprox g μ S P₂ D₂) :
    SupportedApprox g μ S (fun x => P₁ x + P₂ x) (fun x => D₁ x + D₂ x) := by
  obtain ⟨v₁, hv₁, H₁, hm₁, hle₁, ht₁⟩ := h₁
  obtain ⟨v₂, hv₂, H₂, hm₂, hle₂, ht₂⟩ := h₂
  refine ⟨fun k x => v₁ k x + v₂ k x, fun k => ⟨(hv₁ k).1.add (hv₂ k).1, (tsupport_add (v₁ k) (v₂ k)).trans (union_subset (hv₁ k).2 (hv₂ k).2)⟩,
    fun k x => 2 * H₁ k x + 2 * H₂ k x, fun k => ((hm₁ k).const_mul 2).add ((hm₂ k).const_mul 2),
    fun k x => ?_, ?_⟩
  · have hd : dform (n := m + 1) (fun x => v₁ k x + v₂ k x) x =
        dform (v₁ k) x + dform (v₂ k) x := dform_add (hv₁ k).1 (hv₂ k).1 x
    have hα : dform (n := m + 1) (fun x => v₁ k x + v₂ k x) x - (D₁ x + D₂ x) =
        (dform (v₁ k) x - D₁ x) + (dform (v₂ k) x - D₂ x) := by
      rw [hd]; abel
    have hf := fns_add_le g x (dform (v₁ k) x - D₁ x) (dform (v₂ k) x - D₂ x)
    have hn : ‖v₁ k x + v₂ k x - (P₁ x + P₂ x)‖ ^ 2 ≤
        2 * ‖v₁ k x - P₁ x‖ ^ 2 + 2 * ‖v₂ k x - P₂ x‖ ^ 2 := by
      have : v₁ k x + v₂ k x - (P₁ x + P₂ x) = (v₁ k x - P₁ x) + (v₂ k x - P₂ x) := by ring
      rw [this]
      have := norm_add_le (v₁ k x - P₁ x) (v₂ k x - P₂ x)
      have h3 := pow_le_pow_left₀ (norm_nonneg _) this 2
      nlinarith [norm_nonneg (v₁ k x - P₁ x), norm_nonneg (v₂ k x - P₂ x),
        sq_nonneg (‖v₁ k x - P₁ x‖ - ‖v₂ k x - P₂ x‖)]
    have e1 : 0 ≤ ‖v₁ k x - P₁ x‖ ^ 2 + formNormSq g (fun x => dform (n := m + 1) (v₁ k) x - D₁ x) x :=
      add_nonneg (sq_nonneg _) (fns_nonneg g x _)
    have e2 : 0 ≤ ‖v₂ k x - P₂ x‖ ^ 2 + formNormSq g (fun x => dform (n := m + 1) (v₂ k) x - D₂ x) x :=
      add_nonneg (sq_nonneg _) (fns_nonneg g x _)
    have hmain : ‖v₁ k x + v₂ k x - (P₁ x + P₂ x)‖ ^ 2 + formNormSq g
        (fun x => dform (n := m + 1) (fun x => v₁ k x + v₂ k x) x - (D₁ x + D₂ x)) x ≤
        2 * (‖v₁ k x - P₁ x‖ ^ 2 + formNormSq g (fun x => dform (n := m + 1) (v₁ k) x - D₁ x) x) +
        2 * (‖v₂ k x - P₂ x‖ ^ 2 + formNormSq g (fun x => dform (n := m + 1) (v₂ k) x - D₂ x) x) := by
      rw [formNormSq_eq_fns, hα]
      have a1 : formNormSq g (fun x => dform (n := m + 1) (v₁ k) x - D₁ x) x =
        fns g x (dform (v₁ k) x - D₁ x) := rfl
      have a2 : formNormSq g (fun x => dform (n := m + 1) (v₂ k) x - D₂ x) x =
        fns g x (dform (v₂ k) x - D₂ x) := rfl
      rw [a1, a2]; linarith
    calc _ ≤ ENNReal.ofReal (2 * (‖v₁ k x - P₁ x‖ ^ 2 + formNormSq g
            (fun x => dform (n := m + 1) (v₁ k) x - D₁ x) x) +
          2 * (‖v₂ k x - P₂ x‖ ^ 2 + formNormSq g
            (fun x => dform (n := m + 1) (v₂ k) x - D₂ x) x)) := ENNReal.ofReal_le_ofReal hmain
      _ = 2 * ENNReal.ofReal (‖v₁ k x - P₁ x‖ ^ 2 + formNormSq g
            (fun x => dform (n := m + 1) (v₁ k) x - D₁ x) x) +
          2 * ENNReal.ofReal (‖v₂ k x - P₂ x‖ ^ 2 + formNormSq g
            (fun x => dform (n := m + 1) (v₂ k) x - D₂ x) x) := by
        rw [ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_mul (by norm_num),
          ENNReal.ofReal_mul (by norm_num)]
        simp
      _ ≤ _ := add_le_add (mul_le_mul' le_rfl (hle₁ k x)) (mul_le_mul' le_rfl (hle₂ k x))
  · have h := (ENNReal.Tendsto.const_mul ht₁ (a := 2) (Or.inr (by simp))).add
      (ENNReal.Tendsto.const_mul ht₂ (a := 2) (Or.inr (by simp)))
    simp only [mul_zero, add_zero] at h
    refine h.congr fun k => ?_
    rw [lintegral_add_left' ((hm₁ k).const_mul 2), lintegral_const_mul'' _ (hm₁ k),
      lintegral_const_mul'' _ (hm₂ k)]

private theorem supported_approx_finset_sum {ι : Type*} {S : Set M} {g : Metric (m + 1) M} {μ : Measure M} (s : Finset ι)
    (P : ι → M → ℂ) (D : ι → Form (m + 1) M) (h : ∀ i ∈ s, SupportedApprox g μ S (P i) (D i)) :
    SupportedApprox g μ S (fun x => ∑ i ∈ s, P i x) (fun x => ∑ i ∈ s, D i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using supported_approx_zero g μ S
  | insert a s ha ih =>
    have h1 := supported_approx_add (h a (Finset.mem_insert_self a s))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))
    simpa only [Finset.sum_insert ha] using h1

section HalfSpace
open TauCeti LocalCalderon.G9
variable {n : ℕ} [NeZero n]

theorem smooth_approx_on_closed_halfSpace {K V : Set (E n)} (hK : IsCompact K)
    (hKH : K ⊆ range (𝓡∂ n)) (hKV : K ⊆ V) (hV : IsOpen V)
    {f : E n → ℂ} {d : Fin n → E n → ℂ}
    (hf : MemLp ((up : Set (E n)).indicator f) 2 volume)
    (hd : ∀ i, MemLp ((up : Set (E n)).indicator (d i)) 2 volume)
    (hfK : ∀ x ∉ K, f x = 0) (hdK : ∀ i x, x ∉ K → d i x = 0)
    (hw : ∀ i, HasWeakLineDerivOn volume (upO n) f (d i) (axis i)) :
    ∃ ψ : ℕ → E n → ℂ, (∀ k, ContDiff ℝ ∞ (ψ k) ∧ HasCompactSupport (ψ k) ∧
      tsupport (ψ k) ∩ range (𝓡∂ n) ⊆ V) ∧
      Tendsto (fun k => eLpNorm (ψ k - f) 2 (volume.restrict (range (𝓡∂ n)))) atTop (𝓝 0) ∧
      ∀ i, Tendsto (fun k => eLpNorm (fun y => fderiv ℝ (ψ k) y (axis i) - d i y)
        2 (volume.restrict (range (𝓡∂ n)))) atTop (𝓝 0) := by
  let F := refl seeleyC seeleyL f
  let G := fun i => refl (cvec i seeleyC) seeleyL (d i)
  have hF : MemLp F 2 volume := memLp_refl seeleyL_pos hf
  have hG (i) : MemLp (G i) 2 volume := memLp_refl seeleyL_pos (hd i)
  have hFG (i) : HasWeakLineDerivOn volume ⊤ F (G i) (axis i) :=
    refl_axis i sum_seeleyC (hw i) (hf.locallyIntegrable (by norm_num))
      ((hd i).locallyIntegrable (by norm_num))
  obtain ⟨φ, hφ, hφ0, hA⟩ := hF.exists_seq_contDiff_hasCompactSupport_tendsto_graph
    (Y := ℂ) (by norm_num : (1 : ℝ≥0∞) ≤ 2) (by norm_num : (2 : ℝ≥0∞) ≠ ⊤)
  have hφ1 (i) : Tendsto (fun k => eLpNorm (fun y => fderiv ℝ (φ k) y (axis i) - G i y) 2 volume)
      atTop (𝓝 0) := by
    have := hA (N := 1) (fun _ => 1) (fun _ _ => axis i) (fun _ => ContinuousLinearMap.id ℝ ℂ)
      (hG i) (fun ψ hψ hψc => by
        have h := (hFG i).integral_lineDeriv_smul_eq_neg_integral_smul ⟨ψ, hψ, hψc, subset_univ _⟩
        simp only [TestFunction.coe_mk] at h
        simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
          iteratedFDeriv_one_apply, ContinuousLinearMap.id_apply, pow_one, neg_smul, one_smul]
        have e : ∀ x, lineDeriv ℝ ψ x (axis i) = fderiv ℝ ψ x (axis i) := fun x =>
          ((hψ.differentiable (by simp)) x).lineDeriv_eq_fderiv
        simp only [e] at h
        rw [h, neg_neg])
    refine this.congr fun k => ?_
    congr 1
    funext y
    simp
  let R := fun j : Fin 2 => (nrm (-seeleyL j)⁻¹ : E n →L[ℝ] E n) '' K
  let K' := K ∪ ⋃ j, R j
  have hK' : IsCompact K' := hK.union (isCompact_iUnion fun j =>
    hK.image (nrm (-seeleyL j)⁻¹).continuous)
  let V' := V ∪ {x : E n | x 0 < 0}
  have hV' : IsOpen V' := hV.union isOpen_lt_zero
  have hKV' : K' ⊆ V' := by
    rintro x (hx | hx)
    · exact Or.inl (hKV hx)
    · obtain ⟨j, y, hy, rfl⟩ := mem_iUnion.mp hx
      by_cases hy0 : 0 < y 0
      · exact Or.inr (by change (nrm (-seeleyL j)⁻¹ y) 0 < 0; rw [nrm_apply_zero]; exact mul_neg_of_neg_of_pos (inv_lt_zero.mpr
          (neg_neg_of_pos (seeleyL_pos j))) hy0)
      · by_cases h0 : y 0 = 0
        · exact Or.inl (by rw [nrm_of_zero _ h0]; exact hKV hy)
        · exact Or.inl (by
            exact False.elim (h0 (le_antisymm (not_lt.mp hy0) (mem_range_iff.mp (hKH hy)))))
  have hrefl (c : Fin 2 → ℝ) {w : E n → ℂ} (hw : ∀ z ∉ K, w z = 0) :
      ∀ z ∉ K', refl c seeleyL w z = 0 := by
    intro z hz
    have h1 : w z = 0 := hw z fun h => hz (Or.inl h)
    have h2 (j : Fin 2) : w (nrm (-seeleyL j) z) = 0 := by
      apply hw
      intro h
      exact hz (Or.inr (mem_iUnion.2 ⟨j, _, h, nrm_inv_nrm (neg_ne_zero.mpr (seeleyL_pos j).ne') z⟩))
    have hzero (x : E n) (hx : w x = 0) : (up : Set (E n)).indicator w x = 0 := by
      by_cases h : x ∈ (up : Set (E n)) <;> simp [Set.indicator_of_mem, Set.indicator_of_notMem, h, hx]
    simp [G9.refl, hzero z h1, fun j => hzero _ (h2 j)]
  obtain ⟨θ, hθ, hθ1, hθc, hθV, hθI⟩ := exists_cutoff hK' hV' hKV'
  obtain ⟨h0, h1⟩ := cutoff_tendsto hθ hθc hθ1 hθI hF.aestronglyMeasurable
    (fun i => (hG i).aestronglyMeasurable) (hrefl _ hfK) (fun i => hrefl _ (hdK i))
    φ (fun k => (hφ k).1) hφ0 hφ1
  let ν := volume.restrict (range (𝓡∂ n))
  have hae : ∀ᵐ y ∂ν, 0 < y 0 := by
    have hnull : ∀ᵐ y ∂(volume : Measure (E n)), y ∉ {z : E n | z 0 = 0} :=
      measure_eq_zero_iff_ae_notMem.1 G9.volume_face_null
    filter_upwards [ae_restrict_of_ae hnull, ae_restrict_mem (𝓡∂ n).isClosed_range.measurableSet]
      with y hy hyH
    exact lt_of_le_of_ne (mem_range_iff.mp hyH) (Ne.symm hy)
  have hFae : F =ᵐ[ν] f := hae.mono fun _ hy => refl_of_pos seeleyL_pos _ hy
  have hGae (i) : G i =ᵐ[ν] d i := hae.mono fun _ hy => refl_of_pos seeleyL_pos _ hy
  refine ⟨fun k y => θ y • φ k y, fun k => ⟨hθ.smul (hφ k).1, (hφ k).2.smul_left (f := θ),
    fun y hy => ?_⟩, ?_, fun i => ?_⟩
  · have hy' := hθV (tsupport_smul_subset_left _ _ hy.1)
    exact hy'.resolve_right (not_lt_of_ge (mem_range_iff.mp hy.2))
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h0 (fun _ => bot_le) fun k => ?_
    rw [← eLpNorm_congr_ae (Filter.EventuallyEq.rfl.sub hFae)]
    exact eLpNorm_mono_measure _ Measure.restrict_le_self
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (h1 i) (fun _ => bot_le) fun k => ?_
    let dφ := fun y => fderiv ℝ (fun z => θ z • φ k z) y (axis i)
    change eLpNorm (dφ - d i) 2 ν ≤ eLpNorm (dφ - G i) 2 volume
    rw [← eLpNorm_congr_ae (Filter.EventuallyEq.rfl.sub (hGae i))]
    exact eLpNorm_mono_measure _ Measure.restrict_le_self

theorem chart_localize_weak {O : Set (E n)} (hO : IsOpen O)
    {w : E n → ℂ} {d : Fin n → E n → ℂ}
    (hw : LocalL2 (O ∩ range (𝓡∂ n)) w) (hd : ∀ i, LocalL2 (O ∩ range (𝓡∂ n)) (d i))
    (hweak : ∀ i, WeakPartial (O ∩ range (𝓡∂ n)) i w (d i))
    {ρ : E n → ℂ} (hρ : ContDiffOn ℝ ∞ ρ (O ∩ range (𝓡∂ n)))
    {K : Set (E n)} (hK : IsCompact K) (hKT : K ⊆ O ∩ range (𝓡∂ n))
    (hρK : ∀ y ∈ O ∩ range (𝓡∂ n), y ∉ K → ρ y = 0) :
    MemLp ((O ∩ range (𝓡∂ n)).indicator (fun y => ρ y * w y)) 2 volume ∧
    (∀ i, MemLp ((O ∩ range (𝓡∂ n)).indicator
      (fun y => ρ y * d i y + dpart i ρ y * w y)) 2 volume) ∧
    (∀ y ∉ K, (O ∩ range (𝓡∂ n)).indicator (fun y => ρ y * w y) y = 0) ∧
    (∀ i, ∀ y ∉ K, (O ∩ range (𝓡∂ n)).indicator
      (fun y => ρ y * d i y + dpart i ρ y * w y) y = 0) ∧
    ∀ i, TauCeti.HasWeakLineDerivOn volume (upO n) ((O ∩ range (𝓡∂ n)).indicator (fun y => ρ y * w y))
      ((O ∩ range (𝓡∂ n)).indicator (fun y => ρ y * d i y + dpart i ρ y * w y)) (axis i) := by
  set T := O ∩ range (𝓡∂ n) with hTdef
  have hT : RelOpen T := ⟨O, hO, rfl⟩
  have hdρ : ∀ i y, y ∈ T → y ∉ K → dpart i ρ y = 0 := by
    intro i y hyT hyK
    have hev : ρ =ᶠ[𝓝[range (𝓡∂ n)] y] fun _ => (0 : ℂ) := by
      have hopen : IsOpen (O ∩ Kᶜ) := hO.inter hK.isClosed.isOpen_compl
      have hy : y ∈ O ∩ Kᶜ := ⟨hyT.1, hyK⟩
      filter_upwards [inter_mem_nhdsWithin (range (𝓡∂ n)) (hopen.mem_nhds hy)] with z hz
      exact hρK z ⟨hz.2.1, hz.1⟩ hz.2.2
    unfold dpart
    rw [hev.fderivWithin_eq (hρK y hyT hyK)]
    simp
  have hFK : ∀ y ∉ K, T.indicator (fun y => ρ y * w y) y = 0 := by
    intro y hy
    by_cases hyT : y ∈ T
    · simp [Set.indicator_of_mem hyT, hρK y hyT hy]
    · simp [Set.indicator_of_notMem hyT]
  have hGK : ∀ i, ∀ y ∉ K, T.indicator (fun y => ρ y * d i y + dpart i ρ y * w y) y = 0 := by
    intro i y hy
    by_cases hyT : y ∈ T
    · simp [Set.indicator_of_mem hyT, hρK y hyT hy, hdρ i y hyT hy]
    · simp [Set.indicator_of_notMem hyT]
  have hρw : LocalL2 T (fun y => ρ y * w y) :=
    LocalL2.smul_continuousOn (c := ρ) hρ.continuousOn hw
  have hρd : ∀ i, LocalL2 T (fun y => ρ y * d i y + dpart i ρ y * w y) := fun i =>
    (LocalL2.smul_continuousOn (c := ρ) hρ.continuousOn (hd i)).add
      (LocalL2.smul_continuousOn (c := dpart i ρ) (contDiffOn_dpart hT hρ i).continuousOn hw)
  have hmem : ∀ {f : E n → ℂ}, LocalL2 T f → (∀ y ∉ K, T.indicator f y = 0) →
      MemLp (T.indicator f) 2 volume := by
    intro f hf hfK
    have : T.indicator f = K.indicator f := by
      funext y
      by_cases hy : y ∈ K
      · rw [Set.indicator_of_mem hy, Set.indicator_of_mem (hKT hy)]
      · rw [Set.indicator_of_notMem hy, hfK y hy]
    rw [this, memLp_indicator_iff_restrict hK.measurableSet.nullMeasurableSet]
    exact hf K hKT hK
  have hmw := hmem hρw hFK
  have hmd := fun i => hmem (hρd i) (hGK i)
  refine ⟨hmw, hmd, hFK, hGK, fun i => ?_⟩

  have hProd := weakPartial_mul hT hρ hw (hweak i)
  have hOpen : IsOpen (O ∩ (up : Set (E n))) := hO.inter isOpen_up
  have hInt : interior T = O ∩ (up : Set (E n)) := interior_inter_range hO
  rw [TauCeti.hasWeakLineDerivOn_iff_locally]
  intro y hy
  by_cases hyo : y ∈ O
  · have hy' : y ∈ interior T := hInt ▸ ⟨hyo, hy⟩
    refine ⟨⟨interior T, isOpen_interior⟩, hy', (hProd.2.congr_ae ?_).congr_ae_deriv ?_⟩
    · exact (ae_restrict_mem isOpen_interior.measurableSet).mono fun z hz =>
        (Set.indicator_of_mem (interior_subset hz : z ∈ T) (fun y => ρ y * w y)).symm
    · exact (ae_restrict_mem isOpen_interior.measurableSet).mono fun z hz =>
        (Set.indicator_of_mem (interior_subset hz : z ∈ T) (fun y => ρ y * d i y + dpart i ρ y * w y)).symm
  · have hyK : y ∉ K := fun hyK => hyo (hKT hyK).1
    refine ⟨⟨Kᶜ, hK.isClosed.isOpen_compl⟩, hyK, ?_⟩
    refine (TauCeti.hasWeakLineDerivOn_zero (μ := (volume : Measure (E n))) (v := axis i)
      (F := ℂ) (Ω := ⟨Kᶜ, hK.isClosed.isOpen_compl⟩)).congr_ae ?_ |>.congr_ae_deriv ?_
    · exact (ae_restrict_mem hK.isClosed.measurableSet.compl).mono fun z hz => (hFK z hz).symm
    · exact (ae_restrict_mem hK.isClosed.measurableSet.compl).mono fun z hz => (hGK i z hz).symm

end HalfSpace

theorem pull_eq_zero_off_half_image (p : M) {φ : E (m + 1) → ℂ} {x : M}
    (hx : x ∉ (extChartAt J p).symm '' (tsupport φ ∩ range J)) : pull p φ x = 0 := by
  by_cases hxs : x ∈ (extChartAt J p).source
  · rw [pull_apply_of_mem p φ hxs]
    refine image_eq_zero_of_notMem_tsupport fun h => hx ⟨_, ⟨h, extChartAt_target_subset_range p
      ((extChartAt J p).map_source hxs)⟩, (extChartAt J p).left_inv hxs⟩
  · exact Set.indicator_of_notMem hxs _

theorem pull_tsupport_half_image (p : M) {φ : E (m + 1) → ℂ}
    (hc : HasCompactSupport φ) (hs : tsupport φ ∩ range J ⊆ (extChartAt J p).target) :
    tsupport (pull p φ) ⊆ (extChartAt J p).symm '' (tsupport φ ∩ range J) := by
  have hC := (hc.isCompact.inter_right ((J).isClosed_range)).image_of_continuousOn
    ((continuousOn_extChartAt_symm (I := J) p).mono hs)
  exact closure_minimal (fun x hx => by by_contra hn; exact hx (pull_eq_zero_off_half_image p hn))
    hC.isClosed

theorem contMDiff_pull_half (p : M) {φ : E (m + 1) → ℂ} (hφ : ContDiff ℝ ∞ φ)
    (hc : HasCompactSupport φ) (hs : tsupport φ ∩ range J ⊆ (extChartAt J p).target) :
    ContMDiff J 𝓘(ℝ, ℂ) ∞ (pull p φ) := by
  intro x
  by_cases hx : x ∈ (extChartAt J p).source
  · have hev : pull p φ =ᶠ[𝓝 x] fun y => φ (extChartAt J p y) :=
      Filter.eventuallyEq_of_mem ((isOpen_extChartAt_source (I := J) p).mem_nhds hx)
        fun y hy => pull_apply_of_mem p φ hy
    refine ContMDiffAt.congr_of_eventuallyEq ?_ hev
    have h1 : ContMDiffAt J 𝓘(ℝ, E (m + 1)) ∞ (extChartAt J p) x :=
      contMDiffAt_extChartAt' (by rwa [← extChartAt_source (I := J)])
    exact (hφ.contMDiff.contMDiffAt).comp x h1
  · have hxC : x ∉ tsupport (pull p φ) := fun h => by
      obtain ⟨y, hy, rfl⟩ := pull_tsupport_half_image p hc hs h
      exact hx ((extChartAt J p).map_target (hs hy))
    exact contMDiffAt_const.congr_of_eventuallyEq (notMem_tsupport_iff_eventuallyEq.mp hxC)

theorem complex_dform_eq_zero_of_notMem_support {φ : M → ℂ} {x : M}
    (hx : x ∉ tsupport φ) : dform (n := m + 1) φ x = 0 := by
  have hev := notMem_tsupport_iff_eventuallyEq.mp hx
  change mfderiv J 𝓘(ℝ, ℂ) φ x = 0
  rw [hev.mfderiv_eq (I := J) (I' := 𝓘(ℝ, ℂ)),
    show mfderiv J 𝓘(ℝ, ℂ) (0 : M → ℂ) x = 0 from mfderiv_const]
  exact ContinuousLinearMap.comp_zero _

private theorem lintegral_energy_chart_measure {k : ℕ} {ν : Measure (E k)} {C : ℝ} (hC : 0 ≤ C) {a : E k → ℂ} {b : Fin k → E k → ℂ}
    (ha : AEStronglyMeasurable a ν) (hb : ∀ i, AEStronglyMeasurable (b i) ν) :
    (∫⁻ y, ENNReal.ofReal (C * (‖a y‖ ^ 2 + ∑ i, ‖b i y‖ ^ 2)) ∂ν) ≤
      ENNReal.ofReal C * (eLpNorm a 2 ν ^ 2 + ∑ i, eLpNorm (b i) 2 ν ^ 2) := by
  have pt : ∀ y, ENNReal.ofReal (C * (‖a y‖ ^ 2 + ∑ i, ‖b i y‖ ^ 2)) =
      ENNReal.ofReal C * (‖a y‖ₑ ^ 2 + ∑ i, ‖b i y‖ₑ ^ 2) := fun y => by
    rw [ENNReal.ofReal_mul hC, ENNReal.ofReal_add (sq_nonneg _)
      (Finset.sum_nonneg fun i _ => sq_nonneg _),
      ENNReal.ofReal_sum_of_nonneg (fun i _ => sq_nonneg _)]
    simp only [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
  simp_rw [pt]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine mul_le_mul' le_rfl ?_
  rw [lintegral_add_left' (ha.eNorm.pow_const 2), lintegral_finsetSum' _
    fun i _ => (hb i).eNorm.pow_const 2, eLpNorm_two_sq ha]
  simp_rw [eLpNorm_two_sq (hb _)]
  exact le_rfl

private theorem energy_pt_out_half (g : Metric (m + 1) M) (p : M) {χ : M → ℝ}
    (u : M → ℂ) (Du : Form (m + 1) M) {φ : E (m + 1) → ℂ} (hc : HasCompactSupport φ)
    (hs : tsupport φ ∩ range J ⊆ (extChartAt J p).target) {x : M}
    (hxφ : x ∉ (extChartAt J p).symm '' (tsupport φ ∩ range J)) (hxχ : x ∉ tsupport χ) :
    ‖pull p φ x - (χ x : ℂ) * u x‖ ^ 2 +
      formNormSq g (fun x => dform (n := m + 1) (pull p φ) x -
        ((χ x : ℂ) • Du x + u x • dform (n := m + 1) (fun x => (χ x : ℂ)) x)) x = 0 := by
  have h1 := pull_eq_zero_off_half_image p hxφ
  have h2 := complex_dform_eq_zero_of_notMem_support (m := m)
    (fun h => hxφ (pull_tsupport_half_image p hc hs h))
  have h3 := dform_eq_zero_of_notMem_tsupport (m := m) (χ := χ) hxχ
  have h4 : χ x = 0 := image_eq_zero_of_notMem_tsupport hxχ
  have h5 : dform (n := m + 1) (pull p φ) x -
        ((χ x : ℂ) • Du x + u x • dform (n := m + 1) (fun x => (χ x : ℂ)) x) = 0 := by
    ext w
    simp [h2, h3, h4]
  rw [formNormSq_eq_fns]
  rw [h5, h1, h4]
  have e : ∀ k : Fin (m + 1), (0 : TangentSpace J x →L[ℝ] ℂ) (axis k) = 0 := fun k => rfl
  have hsum : fns g x (0 : TangentSpace J x →L[ℝ] ℂ) = 0 := by
    unfold fns
    apply Finset.sum_eq_zero
    intro i _
    apply Finset.sum_eq_zero
    intro j _
    rw [e i, e j]
    simp
  rw [hsum]
  simp




private theorem supported_approx_piece {g : Metric (m + 1) M} {μ : Measure M} (hμ : MetricVolume g μ)
    {u : M → ℂ} {Du : Form (m + 1) M} (p : M)
    (hU : LocalL2 (extChartAt J p).target (u ∘ (extChartAt J p).symm))
    (hd : ∀ i, WeakPartial (extChartAt J p).target i (u ∘ (extChartAt J p).symm)
      (fun y => Du ((extChartAt J p).symm y) (frame p y i)))
    {W : Set M} (hW : IsOpen W)
    {χ : M → ℝ} (hχ : ContMDiff J 𝓘(ℝ, ℝ) ∞ χ) (hχs : tsupport χ ⊆ (extChartAt J p).source ∩ W) :
    SupportedApprox g μ W (fun x => (χ x : ℂ) * u x)
      (fun x => (χ x : ℂ) • Du x + u x • dform (n := m + 1) (fun x => (χ x : ℂ)) x) := by
  set e := extChartAt J p with he
  obtain ⟨O, hO, hOT⟩ := extChartAt_target_eq_inter (m := m) (M := M) p
  have hwL := hU
  set w : E (m + 1) → ℂ := fun y => u (e.symm y) with hw
  set d : Fin (m + 1) → E (m + 1) → ℂ := fun i y => Du (e.symm y) (frame p y i) with hdd
  have hwL' : LocalL2 (O ∩ range J) w := by rw [← hOT]; exact hwL
  have hd' : ∀ i, WeakPartial (O ∩ range J) i w (d i) := fun i => by
    rw [← hOT]
    exact hd i
  have hχC : ContMDiff J 𝓘(ℝ, ℂ) ∞ (fun x => (χ x : ℂ)) :=
    (Complex.ofRealCLM.contDiff.contMDiff).comp hχ
  set ρ : E (m + 1) → ℂ := fun y => ((χ (e.symm y) : ℝ) : ℂ) with hρdef
  have hρ : ContDiffOn ℝ ∞ ρ (O ∩ range J) := by
    rw [← hOT]; exact contDiffOn_comp_symm hχC p
  have hKc : IsCompact (tsupport χ) := (isClosed_tsupport χ).isCompact
  set K : Set (E (m + 1)) := e '' tsupport χ with hKdef
  have hKcomp : IsCompact K := hKc.image_of_continuousOn ((continuousOn_extChartAt p).mono (hχs.trans inter_subset_left))
  have hKT : K ⊆ e.target := by
    rintro _ ⟨x, hx, rfl⟩; exact e.map_source (hχs hx).1
  have hKT' : K ⊆ O ∩ range J := by rw [← hOT]; exact hKT
  have hρK : ∀ y ∈ O ∩ range J, y ∉ K → ρ y = 0 := by
    intro y hy hyK
    have hyT : y ∈ e.target := by rw [hOT]; exact hy
    have hxt : e.symm y ∉ tsupport χ := fun h => hyK ⟨_, h, e.right_inv hyT⟩
    simp [hρdef, image_eq_zero_of_notMem_tsupport hxt]
  obtain ⟨hfL, hgL, hfK, hgK, hweak⟩ := chart_localize_weak hO hwL' (fun i => (hd' i).1) hd' hρ hKcomp hKT' hρK
  set f : E (m + 1) → ℂ := (O ∩ range J).indicator (fun y => ρ y * w y) with hfdef
  set gg : Fin (m + 1) → E (m + 1) → ℂ := fun i =>
    (O ∩ range J).indicator (fun y => ρ y * d i y + dpart i ρ y * w y) with hggdef
  obtain ⟨V, hVo, hVeq⟩ := continuousOn_iff'.1 (continuousOn_extChartAt_symm (I := J) p) W hW
  have hKVO : K ⊆ V ∩ O := by
    intro y hy
    have ht := hKT hy
    have hW' : y ∈ e.symm ⁻¹' W ∩ e.target := by
      refine ⟨?_, ht⟩
      obtain ⟨x, hx, rfl⟩ := hy
      change e.symm (e x) ∈ W
      rw [e.left_inv (hχs hx).1]
      exact (hχs hx).2
    change y ∈ (extChartAt J p).symm ⁻¹' W ∩ (extChartAt J p).target at hW'
    rw [hVeq] at hW'
    exact ⟨hW'.1, (hKT' hy).1⟩
  obtain ⟨δ, hδ, hcth⟩ := hKcomp.exists_cthickening_subset_open (hVo.inter hO) hKVO
  set Kt : Set (E (m + 1)) := Metric.cthickening δ K ∩ range J with hKtdef
  have hKtc : IsCompact Kt := hKcomp.cthickening.inter_right ((J).isClosed_range)
  have hKtT : Kt ⊆ e.target := by
    intro y hy; rw [hOT]; exact ⟨(hcth hy.1).2, hy.2⟩
  have hKtW : MapsTo e.symm Kt W := by
    intro y hy
    have hm : y ∈ V ∩ (extChartAt J p).target := ⟨(hcth hy.1).1, hKtT hy⟩
    rw [← hVeq] at hm
    exact hm.1
  let ν := volume.restrict (range J)
  obtain ⟨ψ, hψ, hψ0, hψ1⟩ := smooth_approx_on_closed_halfSpace hKcomp
    (hKT'.trans inter_subset_right) (Metric.self_subset_thickening hδ K) Metric.isOpen_thickening
    (hfL.indicator (G9.isOpen_up.measurableSet.nullMeasurableSet)) (fun i => (hgL i).indicator (G9.isOpen_up.measurableSet.nullMeasurableSet))
    hfK hgK hweak
  have hex (k : ℕ) : ∃ j,
      eLpNorm (ψ j - f) 2 ν < ENNReal.ofReal (1 / ((k : ℝ) + 1)) ∧
      ∀ i, eLpNorm (fun y => fderiv ℝ (ψ j) y (axis i) - gg i y) 2 ν <
        ENNReal.ofReal (1 / ((k : ℝ) + 1)) := by
    have hpos : 0 < ENNReal.ofReal (1 / ((k : ℝ) + 1)) := ENNReal.ofReal_pos.2 (by positivity)
    exact ((hψ0.eventually (gt_mem_nhds hpos)).and
      (eventually_all.2 fun i => (hψ1 i).eventually (gt_mem_nhds hpos))).exists
  choose j hφ0 hφ1 using hex
  let φ := fun k => ψ (j k)
  have hφ (k) := (hψ (j k)).1
  have hφc (k) := (hψ (j k)).2.1
  have hφKt (k : ℕ) : tsupport (φ k) ∩ range J ⊆ Kt := fun y hy =>
    ⟨Metric.thickening_subset_cthickening _ _ ((hψ (j k)).2.2 hy), hy.2⟩
  have hφT (k : ℕ) : tsupport (φ k) ∩ range J ⊆ e.target := (hφKt k).trans hKtT
  obtain ⟨Λ, hΛ1, m₀, hm₀, hb⟩ := exists_chart_bounds g p hKtc hKtT
  have hΛ0 : 0 ≤ Λ := by linarith
  set C₁ : ℝ := 1 + ((m + 1 : ℕ) : ℝ) * Λ with hC₁
  have hC₁0 : 0 ≤ C₁ := by positivity
  have hKKt : K ⊆ Kt := fun y hy => ⟨Metric.self_subset_cthickening _ hy, (hKT' hy).2⟩
  set Hch : ℕ → E (m + 1) → ℝ≥0∞ := fun k y => ENNReal.ofReal (C₁ * (‖φ k y - f y‖ ^ 2 +
    ∑ i, ‖fderiv ℝ (φ k) y (axis i) - gg i y‖ ^ 2)) with hHch
  have hfm : AEStronglyMeasurable f volume := hfL.aestronglyMeasurable
  have hgm : ∀ i, AEStronglyMeasurable (gg i) volume := fun i => (hgL i).aestronglyMeasurable
  have hHm : ∀ k, AEMeasurable (Hch k) volume := by
    intro k
    have h1 : AEMeasurable (fun y => ‖φ k y - f y‖) volume :=
      (((hφ k).continuous.aestronglyMeasurable.sub hfm).norm).aemeasurable
    have h2 : ∀ i, AEMeasurable (fun y => ‖fderiv ℝ (φ k) y (axis i) - gg i y‖) volume := fun i =>
      ((((hφ k).continuous_fderiv (by simp)).clm_apply continuous_const).aestronglyMeasurable.sub
        (hgm i)).norm.aemeasurable
    have h3 : AEMeasurable (fun y => C₁ * (‖φ k y - f y‖ ^ 2 +
        ∑ i, ‖fderiv ℝ (φ k) y (axis i) - gg i y‖ ^ 2)) volume :=
      ((h1.pow_const 2).add (Finset.aemeasurable_fun_sum _ fun i _ => (h2 i).pow_const 2)).const_mul _
    exact ENNReal.measurable_ofReal.comp_aemeasurable h3
  refine ⟨fun k => pull p (φ k), fun k => ⟨contMDiff_pull_half p (hφ k) (hφc k) (hφT k),
    (pull_tsupport_half_image p (hφc k) (hφT k)).trans
      (image_subset_iff.2 ((hKtW).mono_left (hφKt k)))⟩,
    fun k => ((e.symm '' Kt).indicator fun x => Hch k (e x)),
    fun k => (lintegral_chart_upper hμ p hKtc hKtT (fun y hy => (hb y hy).2.2) (hHm k)).1,
    ?_, ?_⟩
  · intro k x
    dsimp only
    by_cases hx : x ∈ e.symm '' Kt
    · rw [Set.indicator_of_mem hx]
      obtain ⟨y, hy, rfl⟩ := hx
      have hyT : y ∈ e.target := hKtT hy
      have hyO : y ∈ O ∩ range J := by rw [← hOT]; exact hyT
      have := energy_pt_in g p u Du (hφ k) hyT (fun i j => ((hb y hy).1 i j).2) (χ := χ)
      have hfy : f y = ρ y * w y := by simp [hfdef, Set.indicator_of_mem hyO]
      have hgy : ∀ i, gg i y = ρ y * d i y + dpart i ρ y * w y := fun i => by
        simp [hggdef, Set.indicator_of_mem hyO]
      have hr : e (e.symm y) = y := e.right_inv hyT
      simp only [hHch, hr, hfy, hgy]
      refine ENNReal.ofReal_le_ofReal ?_
      exact this
    · rw [Set.indicator_of_notMem hx]
      have hxφ : x ∉ e.symm '' (tsupport (φ k) ∩ range J) := fun h => hx (Set.image_mono (hφKt k) h)
      have hxχ : x ∉ tsupport χ := fun h => hx ⟨e x, hKKt ⟨x, h, rfl⟩, e.left_inv (hχs h).1⟩
      rw [energy_pt_out_half g p u Du (hφc k) (hφT k) hxφ hxχ]
      simp
  · have hε : Tendsto (fun k : ℕ => ENNReal.ofReal (1 / ((k : ℝ) + 1))) atTop (𝓝 0) := by
      rw [← ENNReal.ofReal_zero]
      exact ENNReal.tendsto_ofReal tendsto_one_div_add_atTop_nhds_zero_nat
    have hlim : Tendsto (fun k : ℕ => ENNReal.ofReal Λ * (ENNReal.ofReal C₁ *
        ((1 + ((m + 1 : ℕ) : ℝ≥0∞)) * ENNReal.ofReal (1 / ((k : ℝ) + 1)) ^ 2))) atTop (𝓝 0) := by
      have h2 : Tendsto (fun k : ℕ => ENNReal.ofReal (1 / ((k : ℝ) + 1)) ^ 2) atTop (𝓝 0) := by
        have h := ((ENNReal.continuous_pow 2).tendsto 0).comp hε
        simp only [Function.comp_def, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow] at h
        exact h
      have h3 := ENNReal.Tendsto.const_mul h2 (a := (1 + ((m + 1 : ℕ) : ℝ≥0∞)))
        (Or.inr (by simp))
      have h4 := ENNReal.Tendsto.const_mul h3 (a := ENNReal.ofReal C₁) (Or.inr (by simp))
      have h5 := ENNReal.Tendsto.const_mul h4 (a := ENNReal.ofReal Λ) (Or.inr (by simp))
      simpa using h5
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim (fun _ => bot_le) ?_
    intro k
    have hup := (lintegral_chart_upper hμ p hKtc hKtT (fun y hy => (hb y hy).2.2) (hHm k)).2
    refine hup.trans ?_
    refine mul_le_mul' le_rfl ?_
    refine (lintegral_mono' (Measure.restrict_mono_set _ inter_subset_right) le_rfl).trans ?_
    refine (lintegral_energy_chart_measure (ν := ν) hC₁0 (a := fun y => φ k y - f y)
      (b := fun i y => fderiv ℝ (φ k) y (axis i) - gg i y)
      (((hφ k).continuous.aestronglyMeasurable.sub hfm).restrict)
      (fun i => ((((hφ k).continuous_fderiv (by simp)).clm_apply
        continuous_const).aestronglyMeasurable.sub (hgm i)).restrict)).trans ?_
    refine mul_le_mul' le_rfl ?_
    have hA : eLpNorm (fun y => φ k y - f y) 2 ν ^ 2 ≤
        ENNReal.ofReal (1 / ((k : ℝ) + 1)) ^ 2 := pow_le_pow_left (hφ0 k).le 2
    have hB : ∑ i, eLpNorm (fun y => fderiv ℝ (φ k) y (axis i) - gg i y) 2 ν ^ 2 ≤
        ∑ _i : Fin (m + 1), ENNReal.ofReal (1 / ((k : ℝ) + 1)) ^ 2 :=
      Finset.sum_le_sum fun i _ => pow_le_pow_left (hφ1 k i).le 2
    calc _ ≤ ENNReal.ofReal (1 / ((k : ℝ) + 1)) ^ 2 +
          ∑ _i : Fin (m + 1), ENNReal.ofReal (1 / ((k : ℝ) + 1)) ^ 2 := add_le_add hA hB
      _ = _ := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, add_mul, one_mul]



private theorem relOpen_chart_preimage (p : M) {S : Set M} (hS : IsOpen S) :
    RelOpen ((extChartAt J p).target ∩ (extChartAt J p).symm ⁻¹' S) := by
  obtain ⟨O, hO, hT⟩ := chartTarget_relOpen (n := m + 1) p
  obtain ⟨V, hV, hVe⟩ := continuousOn_iff'.1 (continuousOn_extChartAt_symm (I := J) p) S hS
  refine ⟨V ∩ O, hV.inter hO, ?_⟩
  rw [inter_comm, hVe, hT, inter_assoc]

private theorem h1Zero_cutoff_off_attachment {g : Metric (m + 1) M} {μ : Measure M}
    {A : Form (m + 1) M} {q u : M → ℂ} {Du : Form (m + 1) M}
    {Γ₀ : Set M} (hΓ₀c : IsClosed Γ₀) (hΓ₀b : Γ₀ ⊆ (J).boundary M)
    (hu : Global.H2Sol g μ A q Γ₀ u Du) {β : M → ℝ} (hβ : ContMDiff J 𝓘(ℝ, ℝ) ∞ β)
    {V : Set M} (hV : IsOpen V) (hΓ₀V : Γ₀ ⊆ V) (hβV : EqOn β 0 V) :
    H1Zero (fun x => (β x : ℂ) * u x)
      (fun x => (β x : ℂ) • Du x + u x • dform (fun y => (β y : ℂ)) x) := by
  intro p
  let e := extChartAt J p
  let T := e.target
  let R₁ := T ∩ e.symm ⁻¹' Γ₀ᶜ
  let R₂ := T ∩ e.symm ⁻¹' V
  have hT : RelOpen T := chartTarget_relOpen p
  have h₁ : RelOpen R₁ := relOpen_chart_preimage p hΓ₀c.isOpen_compl
  have h₂ : RelOpen R₂ := relOpen_chart_preimage p hV
  have hcov : T ⊆ R₁ ∪ R₂ := by
    intro y hy
    by_cases hg : e.symm y ∈ Γ₀
    · exact Or.inr ⟨hy, hΓ₀V hg⟩
    · exact Or.inl ⟨hy, hg⟩
  have hR₁ : R₁ = interior T ∪ (T ∩ e.symm ⁻¹' ((J).boundary M \ Γ₀)) := by
    ext y
    constructor
    · rintro ⟨hy, hg⟩
      by_cases hb : e.symm y ∈ (J).boundary M
      · exact Or.inr ⟨hy, hb, hg⟩
      · left
        have hi : e.symm y ∈ (J).interior M := (ModelWithCorners.compl_boundary (I := J) (M := M)) ▸ hb
        have hp := (isInteriorPoint_iff_chart p (e.map_target hy)).1 hi
        change 0 < e (e.symm y) 0 at hp
        rw [e.right_inv hy] at hp
        obtain ⟨O, hO, hTO⟩ := hT
        rw [hTO, interior_inter_range hO]
        exact ⟨(hTO ▸ hy).1, hp⟩
    · rintro (hy | ⟨hy, -, hg⟩)
      · have hyT := interior_subset hy
        obtain ⟨O, hO, hTO⟩ := hT
        rw [hTO, interior_inter_range hO] at hy
        have hp : e.symm y ∈ (J).interior M := by
          apply (isInteriorPoint_iff_chart p (e.map_target hyT)).2
          change 0 < e (e.symm y) 0
          rw [e.right_inv hyT]
          exact hy.2
        exact ⟨hyT, fun hg => disjoint_left.mp (J).disjoint_interior_boundary hp (hΓ₀b hg)⟩
      · exact ⟨hy, hg⟩
  let U := fun y => u (e.symm y)
  let D := fun i y => Du (e.symm y) (frame p y i)
  let ρ := fun y => (β (e.symm y) : ℂ)
  let W := fun y => ρ y * U y
  let Wd := fun i y => ρ y * D i y + dpart i ρ y * U y
  have hρC : ContMDiff J 𝓘(ℝ, ℂ) ∞ (fun y => (β y : ℂ)) :=
    Complex.ofRealCLM.contDiff.contMDiff.comp hβ
  have hρ : ContDiffOn ℝ ∞ ρ T := contDiffOn_comp_symm hρC p
  obtain ⟨hU, hD₀, hb⟩ := hu.1 p
  have hD (i) : WeakPartial T i U (D i) := (hD₀ i).1
  have hW : LocalL2 T W := LocalL2.smul_continuousOn (c := ρ) hρ.continuousOn hU
  have hWd (i) : WeakPartial T i W (Wd i) := weakPartial_mul hT hρ hU (hD i)
  have hb₁ : ByParts R₁ 0 W (Wd 0) := by
    refine byParts_mul h₁ (hρ.mono inter_subset_left) (G9.LocalL2.mono_set hU inter_subset_left)
      (G9.LocalL2.mono_set (hD 0).1 inter_subset_left) ?_
    rwa [hR₁]
  have hρ₂ (y) (hy : y ∈ R₂) : ρ y = 0 := by simp [ρ, hβV hy.2]
  have hdρ₂ (y) (hy : y ∈ R₂) : dpart 0 ρ y = 0 := by
    obtain ⟨O, hO, hRO⟩ := h₂
    have hy' : y ∈ O ∩ range J := hRO ▸ hy
    have hev : ρ =ᶠ[𝓝[range J] y] fun _ => 0 := by
      filter_upwards [inter_range_mem_nhdsWithin hO hy'.1] with z hz
      exact hρ₂ z (hRO ▸ hz)
    unfold dpart
    rw [hev.fderivWithin_eq (hρ₂ y hy)]
    simp
  have hb₂ : ByParts R₂ 0 W (Wd 0) := by
    refine byParts_congr h₂ (fun y hy => ?_) (fun y hy => ?_)
      (show ByParts R₂ 0 (0 : E (m + 1) → ℂ) 0 from by intro φ hs hc hs'; simp)
    · simp [W, hρ₂ y hy]
    · simp [Wd, hρ₂ y hy, hdρ₂ y hy]
  have hbW := T1Div.byParts_glue hT h₁ h₂ inter_subset_left inter_subset_left hcov
    (G9.LocalL2.mono_set hW inter_subset_left) (G9.LocalL2.mono_set (hWd 0).1 inter_subset_left)
    (G9.LocalL2.mono_set hW inter_subset_left) (G9.LocalL2.mono_set (hWd 0).1 inter_subset_left) hb₁ hb₂
  have hform (i : Fin (m + 1)) : EqOn (Wd i) (fun y =>
      (show TangentSpace J (e.symm y) →L[ℝ] ℂ from
        (β (e.symm y) : ℂ) • Du (e.symm y) +
          u (e.symm y) • dform (fun x => (β x : ℂ)) (e.symm y)) (frame p y i)) T := by
    intro y hy
    have he : dhk (fun x => (β x : ℂ)) p i y = dpart i ρ y :=
      dhk_eq_fderivWithin _ p hy i
    rw [show Wd i y = ρ y * D i y + dpart i ρ y * U y from rfl, ← he]
    let L : TangentSpace J (e.symm y) →L[ℝ] ℂ := dform (fun x => (β x : ℂ)) (e.symm y)
    change (β (e.symm y) : ℂ) * D i y + L (frame p y i) * U y =
      ((β (e.symm y) : ℂ) • Du (e.symm y) + U y • L) (frame p y i)
    rw [_root_.add_apply, _root_.smul_apply, _root_.smul_apply, smul_eq_mul, smul_eq_mul]
    rw [mul_comm (U y)]
  exact ⟨hW, fun i => weakPartial_congr hT (fun _ _ => rfl) (hform i) (hWd i),
    byParts_congr hT (fun _ _ => rfl) (hform 0) hbW⟩

private theorem supported_approx_cutoff {g : Metric (m + 1) M} {μ : Measure M} (hμ : MetricVolume g μ)
    {u : M → ℂ} {Du : Form (m + 1) M}
    (hu : ∀ p : M, LocalL2 (extChartAt J p).target (u ∘ (extChartAt J p).symm))
    (hDu : ∀ (p : M) (i : Fin (m + 1)), WeakPartial (extChartAt J p).target i
      (u ∘ (extChartAt J p).symm) (fun y => Du ((extChartAt J p).symm y) (frame p y i)))
    {W : Set M} (hW : IsOpen W) {χ : M → ℝ} (hχ : ContMDiff J 𝓘(ℝ, ℝ) ∞ χ)
    (hχW : tsupport χ ⊆ W) :
    SupportedApprox g μ W (fun x => (χ x : ℂ) * u x)
      (fun x => (χ x : ℂ) • Du x + u x • dform (fun y => (χ y : ℂ)) x) := by
  obtain ⟨f, hf⟩ := SmoothPartitionOfUnity.exists_isSubordinate (I := J) (ι := M) isClosed_univ
    (fun x => (extChartAt J x).source) (fun x => isOpen_extChartAt_source x)
    (fun x _ => mem_iUnion.2 ⟨x, mem_extChartAt_source x⟩)
  have hfin : {i | (Function.support (f i) ∩ (univ : Set M)).Nonempty}.Finite :=
    f.locallyFinite.finite_nonempty_inter_compact isCompact_univ
  set s := hfin.toFinset with hs
  have hsum : ∀ x, ∑ i ∈ s, f i x = 1 := by
    intro x
    rw [← f.sum_eq_one (Set.mem_univ x)]
    symm
    refine finsum_eq_sum_of_support_subset _ fun i hi => ?_
    simp only [Function.mem_support] at hi
    simp only [hs, Finite.coe_toFinset, mem_ofPred_eq]
    exact ⟨x, hi, mem_univ x⟩
  let β (j : M) (x : M) := χ x * f j x
  have hβ (j) : ContMDiff J 𝓘(ℝ, ℝ) ∞ (β j) := hχ.mul (f j).contMDiff
  have hsβ (j) : tsupport (β j) ⊆ (extChartAt J j).source ∩ W := fun x hx =>
    ⟨hf j (tsupport_mul_subset_right hx), hχW (tsupport_mul_subset_left hx)⟩
  have hap := supported_approx_finset_sum (g := g) (μ := μ) s
    (fun j x => (β j x : ℂ) * u x)
    (fun j x => (β j x : ℂ) • Du x + u x • dform (fun x => (β j x : ℂ)) x)
    (fun j _ => supported_approx_piece hμ j (hu j) (hDu j) hW (hβ j) (hsβ j))
  have hβsum (x : M) : ∑ j ∈ s, (β j x : ℂ) = (χ x : ℂ) := by
    have h : ∑ j ∈ s, β j x = χ x := by
      simp only [β, ← Finset.mul_sum, hsum x, mul_one]
    exact_mod_cast h
  have hP : (fun x => ∑ j ∈ s, (β j x : ℂ) * u x) = fun x => (χ x : ℂ) * u x := by
    funext x
    rw [← Finset.sum_mul, hβsum]
  have hD : (fun x => ∑ j ∈ s, ((β j x : ℂ) • Du x +
      u x • dform (fun x => (β j x : ℂ)) x)) =
      fun x => (χ x : ℂ) • Du x + u x • dform (fun y => (χ y : ℂ)) x := by
    funext x
    rw [Finset.sum_add_distrib, ← Finset.sum_smul, ← Finset.smul_sum, hβsum,
      ← dform_finset_sum s (fun j x => (β j x : ℂ))
        (fun j _ => (Complex.ofRealCLM.contDiff.contMDiff).comp (hβ j)) x]
    congr 3
    funext y
    exact hβsum y
  rwa [hP, hD] at hap

private theorem interior_approx_succ (g : Metric (m + 1) M) {μ : Measure M} (hμ : MetricVolume g μ)
    {u : M → ℂ} {Du : Form (m + 1) M} (hu : H1Zero u Du) :
    SupportedApprox g μ ((J).interior M) u Du := by
  obtain ⟨f, hf⟩ := SmoothPartitionOfUnity.exists_isSubordinate (I := J) (ι := M) isClosed_univ
    (fun x => (extChartAt J x).source) (fun x => isOpen_extChartAt_source x)
    (fun x _ => mem_iUnion.2 ⟨x, mem_extChartAt_source x⟩)
  have hfin : {i | (Function.support (f i) ∩ (univ : Set M)).Nonempty}.Finite :=
    f.locallyFinite.finite_nonempty_inter_compact isCompact_univ
  set s := hfin.toFinset with hs
  have hsum : ∀ x, ∑ i ∈ s, f i x = 1 := by
    intro x
    rw [← f.sum_eq_one (Set.mem_univ x)]
    symm
    refine finsum_eq_sum_of_support_subset _ fun i hi => ?_
    simp only [Function.mem_support] at hi
    simp only [hs, Finite.coe_toFinset, mem_ofPred_eq]
    exact ⟨x, hi, mem_univ x⟩
  have hap := supported_approx_finset_sum (g := g) (μ := μ) s
    (fun j x => (f j x : ℂ) * u x)
    (fun j x => (f j x : ℂ) • Du x + u x • dform (n := m + 1) (fun x => (f j x : ℂ)) x)
    (fun j _ => interior_approx_piece hμ hu j (f j).contMDiff (hf j))
  have hP : (fun x => ∑ j ∈ s, (f j x : ℂ) * u x) = u := by
    funext x
    rw [← Finset.sum_mul]
    have : ∑ j ∈ s, (f j x : ℂ) = 1 := by exact_mod_cast congrArg (fun r : ℝ => (r : ℂ)) (hsum x)
    rw [this, one_mul]
  have hD : (fun x => ∑ j ∈ s, ((f j x : ℂ) • Du x +
      u x • dform (n := m + 1) (fun x => (f j x : ℂ)) x)) = Du := by
    funext x
    rw [Finset.sum_add_distrib, ← Finset.sum_smul, ← Finset.smul_sum]
    have h1 : ∑ j ∈ s, (f j x : ℂ) = 1 := by exact_mod_cast congrArg (fun r : ℝ => (r : ℂ)) (hsum x)
    have h2 : ∑ j ∈ s, dform (n := m + 1) (fun x => (f j x : ℂ)) x = 0 := by
      rw [← dform_finset_sum s (fun j x => (f j x : ℂ))
        (fun j _ => (Complex.ofRealCLM.contDiff.contMDiff).comp (f j).contMDiff) x]
      have : (fun y => ∑ j ∈ s, (f j y : ℂ)) = fun _ => (1 : ℂ) := by
        funext y; exact_mod_cast congrArg (fun r : ℝ => (r : ℂ)) (hsum y)
      rw [this]; unfold dform; exact mfderiv_const
    rw [h1, h2]; simp
  rw [hP, hD] at hap
  exact hap

private theorem SupportedApprox.mono {g : Metric (m + 1) M} {μ : Measure M} {S T : Set M}
    {u : M → ℂ} {Du : Form (m + 1) M} (h : SupportedApprox g μ S u Du) (hle : S ⊆ T) :
    SupportedApprox g μ T u Du := by
  obtain ⟨v, hv, H⟩ := h
  exact ⟨v, fun k => ⟨(hv k).1, (hv k).2.trans hle⟩, H⟩

/-- Supported traces are approximated by smooth lifts in the energy norm. A cutoff equal to one
near the attachment isolates the boundary trace; the remaining term is approximated by
interior-supported functions. -/
theorem supported_lift_density {g : Metric (m + 1) M} {μ : Measure M} (hμ : MetricVolume g μ)
    {A : Form (m + 1) M} {q u : M → ℂ} {Du : Form (m + 1) M} {Γ Γ₀ : Set M}
    (hΓ : Patch (m + 1) Γ) (hΓ₀ : IsCompact Γ₀) (hsub : Γ₀ ⊆ Γ)
    (hu : Global.H2Sol g μ A q Γ₀ u Du) :
    ∃ v : ℕ → M → ℂ, (∀ k, TestTrace (m + 1) Γ (v k)) ∧
      Tendsto (fun k => ∫⁻ x, ENNReal.ofReal (‖v k x - u x‖ ^ 2 +
        formNormSq g (fun x => dform (n := m + 1) (v k) x - Du x) x) ∂μ) atTop (𝓝 0) := by
  obtain ⟨W, hW, hWΓ⟩ := isOpen_induced_iff.1 hΓ.2.2
  have hWb {x : M} (hxW : x ∈ W) (hxb : x ∈ (J).boundary M) : x ∈ Γ := by
    have h : (⟨x, hxb⟩ : (J).boundary M) ∈ Subtype.val ⁻¹' W := hxW
    rw [hWΓ] at h
    exact h
  have hΓ₀W : Γ₀ ⊆ W := by
    intro x hx
    have hb := hΓ.2.1 (hsub hx)
    have h : (⟨x, hb⟩ : (J).boundary M) ∈ Subtype.val ⁻¹' Γ := hsub hx
    rw [← hWΓ] at h
    exact h
  obtain ⟨χ, hχ, hχ₁, _, hχW, _⟩ := hΓ₀.exists_contMDiff_one_nhds_tsupport_subset J hW hΓ₀W
  let β : M → ℝ := fun x => 1 - χ x
  have hβ : ContMDiff J 𝓘(ℝ, ℝ) ∞ β := contMDiff_const.sub hχ
  obtain ⟨V, hV, hΓ₀V, hχV⟩ := mem_nhdsSet_iff_exists.mp hχ₁
  have hβV : EqOn β 0 V := by
    intro x hx
    have h : χ x = 1 := hχV hx
    change 1 - χ x = 0
    rw [h, sub_self]
  have hzh := h1Zero_cutoff_off_attachment hΓ₀.isClosed (hsub.trans hΓ.2.1) hu hβ hV hΓ₀V hβV
  have h0 := (interior_approx_succ g hμ hzh).mono (subset_union_right (s := W))
  have h1 := (supported_approx_cutoff hμ (fun p => (hu.1 p).1) (fun p i => ((hu.1 p).2.1 i).1)
    hW hχ hχW).mono (subset_union_left (t := (J).interior M))
  have hap := supported_approx_add h1 h0
  have e (x : M) : (χ x : ℂ) + (β x : ℂ) = 1 := by
    have h : χ x + β x = 1 := by simp [β]
    exact_mod_cast h
  have hχc : ContMDiff J 𝓘(ℝ, ℂ) ∞ (fun x => (χ x : ℂ)) :=
    Complex.ofRealCLM.contDiff.contMDiff.comp hχ
  have hβc : ContMDiff J 𝓘(ℝ, ℂ) ∞ (fun x => (β x : ℂ)) :=
    Complex.ofRealCLM.contDiff.contMDiff.comp hβ
  have eD (x : M) : dform (n := m + 1) (fun y => (χ y : ℂ)) x + dform (n := m + 1) (fun y => (β y : ℂ)) x = 0 := by
    rw [← dform_add hχc hβc x]
    change dform (n := m + 1) (fun y => (χ y : ℂ) + (β y : ℂ)) x = 0
    rw [show (fun y => (χ y : ℂ) + (β y : ℂ)) = (fun _ : M => (1 : ℂ)) from funext e]
    exact mfderiv_const
  have hp : (fun x => (χ x : ℂ) * u x + (β x : ℂ) * u x) = u := by
    funext x
    rw [← add_mul, e, one_mul]
  have hd : (fun x => ((χ x : ℂ) • Du x + u x • dform (n := m + 1) (fun y => (χ y : ℂ)) x) +
      ((β x : ℂ) • Du x + u x • dform (n := m + 1) (fun y => (β y : ℂ)) x)) = Du := by
    funext x
    calc
      _ = ((χ x : ℂ) + (β x : ℂ)) • Du x +
          u x • (dform (n := m + 1) (fun y => (χ y : ℂ)) x + dform (n := m + 1) (fun y => (β y : ℂ)) x) := by
        apply ContinuousLinearMap.ext
        intro z
        change (χ x : ℂ) * Du x z + u x * dform (n := m + 1) (fun y => (χ y : ℂ)) x z +
          ((β x : ℂ) * Du x z + u x * dform (n := m + 1) (fun y => (β y : ℂ)) x z) =
          ((χ x : ℂ) + (β x : ℂ)) * Du x z +
            u x * (dform (n := m + 1) (fun y => (χ y : ℂ)) x z +
             dform (n := m + 1) (fun y => (β y : ℂ)) x z)
        ring
      _ = _ := by
        rw [e, eD, one_smul]
        apply ContinuousLinearMap.ext
        intro z
        change Du x z + u x * (0 : ℂ) = Du x z
        rw [mul_zero, add_zero]
  rw [hp, hd] at hap
  obtain ⟨v, hv, H, _, hle, ht⟩ := hap
  refine ⟨v, fun k => ⟨(hv k).1, ?_⟩, tendsto_of_tendsto_of_tendsto_of_le_of_le
    tendsto_const_nhds ht (fun _ => bot_le) (fun k => lintegral_mono (hle k))⟩
  intro x hx
  have h := tsupport_comp_subset_preimage (v k) continuous_subtypeVal hx
  rcases (hv k).2 h with hxW | hxI
  · exact hWb hxW x.2
  · exact (disjoint_left.mp (J).disjoint_interior_boundary hxI x.2).elim

theorem interior_density_succ (g : Metric (m + 1) M) {μ : Measure M} (hμ : MetricVolume g μ)
    {u : M → ℂ} {Du : Form (m + 1) M} (hu : H1Zero u Du) :
    ∃ v : ℕ → M → ℂ,
      (∀ k, ContMDiff J 𝓘(ℝ, ℂ) ∞ (v k) ∧ tsupport (v k) ⊆ (J).interior M) ∧
      Tendsto (fun k => ∫⁻ x, ENNReal.ofReal (‖v k x - u x‖ ^ 2 +
        formNormSq g (fun x => dform (n := m + 1) (v k) x - Du x) x) ∂μ) atTop (𝓝 0) := by
  have hap := interior_approx_succ g hμ hu
  obtain ⟨v, hv, H, hm, hle, ht⟩ := hap
  refine ⟨v, hv, tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht
    (fun _ => bot_le) fun k => lintegral_mono fun x => hle k x⟩


#print axioms interior_density_succ

end LocalCalderon.SmoothDens

@[expose] public section
noncomputable section
namespace LocalCalderon.SmoothDens
set_option linter.unusedSectionVars false
open Set MeasureTheory Filter TopologicalSpace
open scoped ContDiff Topology ENNReal Manifold
set_option linter.unusedSectionVars false

variable {m : ℕ} {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace (m + 1)) M] [IsManifold (𝓡∂ (m + 1)) ∞ M]
  [MeasurableSpace M] [BorelSpace M] [CompactSpace M]
local notation "J" => 𝓡∂ (m + 1)
local notation "Cc" => 𝓘(ℝ, ℂ)

private theorem memLp_atlas_jet (𝒜 : FinAtlas (m + 1) M) {g : Metric (m + 1) M}
    {μ : Measure M} (hμ : MetricVolume g μ) {u : M → ℂ} {Du : Form (m + 1) M}
    (hu : ∀ p : M, LocalL2 (extChartAt J p).target (u ∘ (extChartAt J p).symm))
    (hDu : ∀ (p : M) (i : Fin (m + 1)), LocalL2 (extChartAt J p).target
      (fun y => Du ((extChartAt J p).symm y) (frame p y i))) :
    MemLp (𝒜.jet u Du) 2 μ := by
  rw [show 𝒜.jet u Du = fun x => ∑ a, (𝒜.P a).indicator (jetAt (𝒜.pt a) u Du) x from
    funext fun x => (𝒜.sum_indicator_P (fun a => jetAt (𝒜.pt a) u Du) x).symm]
  refine memLp_finsetSum Finset.univ fun a _ => (memLp_indicator_iff_restrict
    (𝒜.measurableSet_P a).nullMeasurableSet).2 ?_
  refine MemLp.mono_measure (Measure.restrict_mono_set _ (𝒜.P_sub_S a)) ?_
  let p := 𝒜.pt a
  let e := extChartAt J p
  change MemLp (jetAt p u Du) 2 (μ.restrict (e.source ∩ e ⁻¹' 𝒜.K a))
  have hKm := (𝒜.isCompact_K a).measurableSet
  refine hμ.memLp_restrict_chart p (𝒜.isCompact_K a) (𝒜.K_sub a) ?_
  refine memLp_piLp_iff.2 fun o => ?_
  cases o with
  | none => exact hu p _ (𝒜.K_sub a) (𝒜.isCompact_K a)
  | some i =>
    refine (hDu p i _ (𝒜.K_sub a) (𝒜.isCompact_K a)).ae_eq ?_
    refine (ae_restrict_mem hKm).mono fun y hy => ?_
    change Du (e.symm y) (frame p y i) = Du (e.symm y) (frame p (e (e.symm y)) i)
    rw [e.right_inv (𝒜.K_sub a hy)]

/-- The weak Green equation against interior-supported smooth tests extends to every smooth
zero-trace test by continuity in the energy norm. -/
theorem greenPair_eq_zero_of_interior_tests {g : Metric (m + 1) M} {μ : Measure M}
    (hμ : MetricVolume g μ) {A : Form (m + 1) M} (hA : SmoothForm A)
    {q u : M → ℂ} (hq : MemLp q ⊤ μ) {Du : Form (m + 1) M}
    (hu : ∀ p : M, LocalL2 (extChartAt J p).target (u ∘ (extChartAt J p).symm))
    (hDu : ∀ (p : M) (i : Fin (m + 1)), LocalL2 (extChartAt J p).target
      (fun y => Du ((extChartAt J p).symm y) (frame p y i)))
    (hint : ∀ v : M → ℂ, ContMDiff J Cc ∞ v → tsupport v ⊆ (J).interior M →
      greenPair g μ A q u Du v = 0)
    {v : M → ℂ} (hv : ContMDiff J Cc ∞ v) (hv₀ : EqOn v 0 ((J).boundary M)) :
    greenPair g μ A q u Du v = 0 := by
  have := hμ.isFiniteMeasure
  obtain ⟨𝒜⟩ := exists_finAtlas (n := m + 1) (M := M)
  obtain ⟨Λ, hco⟩ := 𝒜.exists_coeffs g hA hq
  have hJ := memLp_atlas_jet 𝒜 hμ hu hDu
  obtain ⟨w, hw, hconv⟩ := interior_density_succ g hμ (h1Zero_of_smooth hv hv₀)
  have hW (k) := 𝒜.memLp_jet (μ := μ) (hw k).1
  have hV := 𝒜.memLp_jet (μ := μ) hv
  let B : ℝ := 1 + ((m + 1 : ℕ) : ℝ) * Λ
  let L : ℕ → ℝ≥0∞ := fun k => ∫⁻ x, ‖𝒜.jet (w k) (dform (w k)) x -
    𝒜.jet v (dform v) x‖ₑ ^ 2 ∂μ
  have hLb (k) : L k ≤ ENNReal.ofReal B * ∫⁻ x, ENNReal.ofReal (‖w k x - v x‖ ^ 2 +
      formNormSq g (fun x => dform (n := m + 1) (w k) x - dform v x) x) ∂μ := by
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_mono fun x => ?_
    have hB : 0 ≤ B := by dsimp [B]; positivity [hco.hΛ1]
    rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _), ← ENNReal.ofReal_mul hB]
    exact ENNReal.ofReal_le_ofReal
      (𝒜.norm_sq_jet_sub_le g (fun x i j => (hco.hΛ x i j).1) v (w k) _ _ x)
  have hL : Tendsto L atTop (𝓝 0) := by
    have h := ENNReal.Tendsto.const_mul (a := ENNReal.ofReal B) hconv
      (Or.inr ENNReal.ofReal_ne_top)
    rw [mul_zero] at h
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h (fun _ => bot_le) hLb
  have hT : Tendsto (fun k => (hW k).toLp _) atTop (𝓝 (hV.toLp _)) := by
    rw [Lp.tendsto_Lp_iff_tendsto_eLpNorm']
    have hc (k) : eLpNorm (⇑((hW k).toLp _) - ⇑(hV.toLp _)) 2 μ = L k ^ (1 / (2 : ℝ)) := by
      rw [eLpNorm_congr_ae ((hW k).coeFn_toLp.sub hV.coeFn_toLp),
        eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num)
          ((hW k).aestronglyMeasurable.sub hV.aestronglyMeasurable)]
      simp [L]
    simp only [hc]
    have h := (ENNReal.continuous_rpow_const (y := 1 / (2 : ℝ))).tendsto 0 |>.comp hL
    simpa [Function.comp_def, ENNReal.zero_rpow_of_pos (show (0 : ℝ) < 1 / 2 by norm_num)] using h
  let F := hco.Bt (hJ.toLp _)
  have hEq {z : M → ℂ} (hz : MemLp (𝒜.jet z (dform z)) 2 μ) :
      F (hz.toLp _) = greenPair g μ A q u Du z := by
    rw [show F (hz.toLp _) = _ from hco.Bt_apply _ _, 𝒜.greenPair_eq g μ]
    exact integral_congr_ae ((hJ.coeFn_toLp.and hz.coeFn_toLp).mono fun x hx => by dsimp only; rw [hx.1, hx.2])
  have hlim := F.continuous.continuousAt.tendsto.comp hT
  have heq : F ∘ (fun k => (hW k).toLp _) = fun _ => 0 :=
    funext fun k => (hEq (hW k)).trans (hint _ (hw k).1 (hw k).2)
  rw [heq] at hlim
  exact (hEq hV).symm.trans (tendsto_nhds_unique hlim tendsto_const_nhds)

#print axioms greenPair_eq_zero_of_interior_tests

end LocalCalderon.SmoothDens

@[expose] public section
noncomputable section
namespace LocalCalderon.Global.ElectricCap
set_option linter.unusedSectionVars false
open Set MeasureTheory Filter TopologicalSpace LocalCalderon.G6
open scoped ContDiff Topology ENNReal Manifold Matrix

variable {m : ℕ} {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace (m + 1)) M] [IsManifold (𝓡∂ (m + 1)) ∞ M]
  [MeasurableSpace M] [BorelSpace M] [CompactSpace M]
local notation "J" => 𝓡∂ (m + 1)
local notation "Cc" => 𝓘(ℝ, ℂ)

/-- Local (H^2) regularity for a homogeneous weak solution written as a smooth lift plus a
zero-trace energy solution. -/
theorem h2Trace_of_weak_lift {g : Metric (m + 1) M} {μ : Measure M} (hμ : MetricVolume g μ)
    {A : Form (m + 1) M} (hA : SmoothForm A) {q : M → ℂ} (hq : MemLp q ⊤ μ)
    {w h : M → ℂ} {Dw : Form (m + 1) M} (hw : H1Zero w Dw)
    (hh : ContMDiff J Cc ∞ h)
    (he : ∀ v : M → ℂ, ContMDiff J Cc ∞ v → EqOn v 0 ((J).boundary M) →
      greenPair g μ A q (w + h) (fun x => Dw x + dform h x) v = 0) :
    H2Trace (w + h) (fun x => Dw x + dform h x) h := by
  apply H2Trace.of_ztm hh
  intro p
  let e := extChartAt J p
  let W := fun y => w (e.symm y)
  let D := fun i y => Dw (e.symm y) (frame p y i)
  let L := fun y => h (e.symm y)
  let DL := dhk (m := m) h p
  have hTrel := chartTarget_relOpen (n := m + 1) p
  obtain ⟨O, hO, hT⟩ := extChartAt_target_eq_inter (m := m) (M := M) p
  obtain ⟨hW, hD, hb⟩ := hw p
  change LocalL2 e.target W at hW
  change ∀ i, WeakPartial e.target i W (D i) at hD
  change ByParts e.target 0 W (D 0) at hb
  have hBP (i) : ByParts e.target i W (D i) := by
    by_cases hi : i = 0
    · rwa [hi]
    · exact byParts_tangential hTrel hi hW (hD i).1 (hD i).2
  have hcancelU (x : M) : (w + h) x - h x = w x :=
    add_sub_cancel_right (w x) (h x)
  have hcancelD (x : M) : Dw x + dform h x -
      (show TangentSpace J x →L[ℝ] ℂ from mfderiv J Cc h x) = Dw x :=
    add_sub_cancel_right _ _
  simp only [hcancelU, hcancelD]
  refine ⟨hW, fun i => ⟨(hD i).1, hBP i⟩, fun i j => ?_⟩
  let Jd := fun y => Real.sqrt (coeff g p y).det
  let gi := fun y => (coeff g p y)⁻¹
  let α := fun i y => A (e.symm y) (frame p y i)
  let Q := fun y => q (e.symm y)
  have hJd : ContDiffOn ℝ ∞ Jd e.target := sqrtDet_contDiffOn g p
  have hgi (i j) : ContDiffOn ℝ ∞ (fun y => gi y i j) e.target := coeffInv_contDiffOn g p i j
  have hα (i) : ContDiffOn ℝ ∞ (α i) e.target := hA p i
  have hL : LocalL2 e.target L := localL2_comp_symm hh p
  have hDL (i) : ContDiffOn ℝ ∞ (DL i) e.target := contDiffOn_dhk hh p i
  have hDLw (i) : WeakPartial e.target i L (DL i) :=
    ⟨localL2_of_continuousOn (hDL i).continuousOn, hasWeakLineDerivOn_dhk hh p i⟩
  have hU : LocalL2 e.target (W + L) := hW.add hL
  have hUD (i) : WeakPartial e.target i (W + L) (D i + DL i) :=
    weakPartial_add (hD i) (hDLw i)
  have hQU := localL2_chart_mul_top hμ p hq hU
  have hF : LocalL2 e.target (0 : E (m + 1) → ℂ) := fun _ _ _ => MemLp.zero
  have heqC := fun (φ : E (m + 1) → ℂ) (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ)
      (hs : tsupport φ ⊆ e.target) (hpos : ∀ y ∈ tsupport φ, 0 < y 0) =>
    chart_weakEq hμ (F := 0) (fun v hv hz => by simpa using he v hv hz) p hφ hc hs hpos
  change e.target = _ at hT
  change ∀ φ : E (m + 1) → ℂ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
    tsupport φ ⊆ e.target → (∀ y ∈ tsupport φ, 0 < y 0) →
    (∫ y in e.target, Jd y * ((∑ i, ∑ j, (gi y i j : ℂ) *
      ((D i + DL i) y + Complex.I * α i y * (W + L) y) *
      ((fderiv ℝ φ y (axis j) : ℂ) - Complex.I * α j y * φ y)) +
      Q y * (W + L) y * φ y)) = ∫ y in e.target, Jd y * ((0 : E (m + 1) → ℂ) y * φ y) at heqC
  rw [hT] at hW hD hb hJd hgi hα hDL hU hUD hQU hF heqC ⊢
  obtain ⟨hG, hGweak⟩ := forcing_eq hO hU hUD hJd hgi hα hQU hF heqC
  let a : E (m + 1) → Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ := fun y i j => Jd y * gi y j i
  let H (i j : Fin (m + 1)) := fun y => (a y i j : ℂ) * DL j y
  have hH (i j) : ContDiffOn ℝ ∞ (H i j) (O ∩ range J) :=
    (Complex.ofRealCLM.contDiff.comp_contDiffOn (hJd.mul (hgi j i))).mul (hDL j)
  let S := fun y => ∑ i, ∑ j, dpart i (H i j) y
  have hS : LocalL2 (O ∩ range J) S :=
    LocalL2.sum Finset.univ fun i _ => LocalL2.sum Finset.univ
      (fun j _ => (weakPartial_of_contDiffOn ⟨O, hO, rfl⟩ (hH i j) i).1)
  refine core_complex hO hW hD hb (a := a) (fun i j => ?_) (fun y hy => ?_)
    (hG.add hS) (fun φ hφ hc hs => ?_) i j
  · exact (hJd.mul (hgi j i)).of_le (by simp)
  · have hy' : y ∈ e.target := hT ▸ hy
    exact ((coeff_posDef g p hy').inv.transpose).smul (Real.sqrt_pos.2 (coeff_det_pos g p hy'))
  · -- Split the principal equation and integrate the smooth lift by parts.
    have hs' : tsupport φ ⊆ interior (O ∩ range J) := by rwa [interior_inter_range hO]
    have hp := hGweak φ hφ hc hs
    have hparts (i j) := (weakPartial_of_contDiffOn ⟨O, hO, rfl⟩ (hH i j) i).2
    have hr (i j) := (hparts i j).integral_fderiv_smul_eq_neg_integral_smul
      (hφ.of_le (by simp)) hc hs'
    have hi (i j) := (hparts i j).integrable_fderiv_smul (hφ.of_le (by simp)) hc hs'
    have hj (i j) := (hparts i j).integrable_smul hφ.continuous hc hs'
    have hsum : (∫ y, ∑ i, ∑ j, fderiv ℝ φ y (axis i) • H i j y) =
        -(∫ y, φ y • S y) := by
      simp only [S, Finset.smul_sum]
      rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ fun j _ => hi i j),
        integral_finsetSum _ (fun i _ => integrable_finsetSum _ fun j _ => hj i j)]
      simp_rw [integral_finsetSum _ (fun j _ => hi _ j),
        integral_finsetSum _ (fun j _ => hj _ j), hr, Finset.sum_neg_distrib]
    have hsT : tsupport φ ⊆ O ∩ range J := hs'.trans interior_subset
    have hleft (i j) : Integrable (fun y => fderiv ℝ φ y (axis i) • ((a y i j : ℂ) * D j y)) := by
      refine integrable_of_memLp_compact hc.isCompact ?_ fun y hy => by
        rw [fderiv_of_notMem_tsupport ℝ hy, _root_.zero_apply, zero_smul]
      apply LocalL2.smul_continuousOn
        (((hφ.continuous_fderiv (by simp)).clm_apply continuous_const).continuousOn) ?_ _ hsT hc.isCompact
      exact LocalL2.smul_continuousOn
        (Complex.continuous_ofReal.comp_continuousOn (hJd.mul (hgi j i)).continuousOn) (hD j).1
    have hGi : Integrable (fun y => φ y • forcing Jd gi α Q (0 : E (m + 1) → ℂ)
        (W + L) (fun i => D i + DL i) y) :=
      integrable_of_memLp_compact hc.isCompact
        (LocalL2.smul_continuousOn hφ.continuous.continuousOn hG _ hsT hc.isCompact)
        (fun y hy => by rw [image_eq_zero_of_notMem_tsupport hy, zero_smul])
    have hSi : Integrable (fun y => φ y • S y) := by
      simp only [S, Finset.smul_sum]
      exact integrable_finsetSum Finset.univ fun i _ => integrable_finsetSum Finset.univ fun j _ => hj i j
    let G := forcing Jd gi α Q (0 : E (m + 1) → ℂ) (W + L) (fun i => D i + DL i)
    let P := fun y => ∑ i, ∑ j, fderiv ℝ φ y (axis i) • ((a y i j : ℂ) * D j y)
    let R := fun y => ∑ i, ∑ j, fderiv ℝ φ y (axis i) • H i j y
    have hP : Integrable P := integrable_finsetSum Finset.univ fun i _ =>
      integrable_finsetSum Finset.univ fun j _ => hleft i j
    have hR : Integrable R := integrable_finsetSum Finset.univ fun i _ =>
      integrable_finsetSum Finset.univ fun j _ => hi i j
    have hPR : (∫ y, P y + R y) = ∫ y, φ y • G y := by
      calc
        _ = ∫ y, ∑ i, ∑ j, ((Jd y : ℂ) * (gi y j i : ℂ)) *
            ((fderiv ℝ φ y (axis i) : ℂ) * (D j + DL j) y) := by
          apply integral_congr_ae (ae_of_all _ fun y => ?_)
          simp only [P, R, H, a, Complex.real_smul, Complex.ofReal_mul, Pi.add_apply,
            mul_add, Finset.sum_add_distrib]
          congr 1 <;> exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
        _ = _ := by simpa only [G, Q, Complex.ofReal_mul, Complex.real_smul, mul_comm] using hp
    calc
      _ = ∫ y, P y := by
        exact integral_congr_ae (ae_of_all _ fun y => Finset.sum_congr rfl fun i _ =>
          Finset.sum_congr rfl fun j _ => by simp only [Complex.real_smul]; ring)
      _ = (∫ y, φ y • G y) + ∫ y, φ y • S y := by
        rw [integral_add hP hR, show (∫ y, R y) = -(∫ y, φ y • S y) from hsum] at hPR
        exact eq_add_of_sub_eq (by simpa only [sub_eq_add_neg] using hPR)
      _ = _ := by
        rw [← integral_add hGi hSi]
        exact integral_congr_ae (ae_of_all _ fun y => by simp only [Q, Complex.real_smul]; ring)

end LocalCalderon.Global.ElectricCap


@[expose] public section
noncomputable section
namespace LocalCalderon.Global.ElectricCap
set_option linter.unusedSectionVars false
open Set MeasureTheory Filter TopologicalSpace FinAtlas
open scoped ContDiff Topology ENNReal Manifold

variable {m : ℕ} {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace (m + 1)) M] [IsManifold (𝓡∂ (m + 1)) ∞ M]
  [MeasurableSpace M] [BorelSpace M] [CompactSpace M]
local notation "J" => 𝓡∂ (m + 1)
local notation "Cc" => 𝓘(ℝ, ℂ)

/-- Smooth lifts whose traces have the permitted support. -/
def traceLifts (Γ : Set M) : Submodule ℂ (M → ℂ) where
  carrier := {v | TestTrace (m + 1) Γ v}
  add_mem' {v w} hv hw :=
    ⟨hv.1.add hw.1, (tsupport_add (fun x : (J).boundary M => v x)
      (fun x : (J).boundary M => w x)).trans (union_subset hv.2 hw.2)⟩
  zero_mem' := ⟨contMDiff_const, by simp [Supported]⟩
  smul_mem' c v hv := ⟨by
    have h : ContMDiff Cc Cc ∞ (fun z : ℂ => c * z) := (contDiff_const.mul contDiff_id).contMDiff
    exact h.comp hv.1, (tsupport_smul_subset_right (fun _ : (J).boundary M => c)
      (fun x : (J).boundary M => v x)).trans hv.2⟩

variable (𝒜 : FinAtlas (m + 1) M) (μ : Measure M) [IsFiniteMeasure μ]

/-- Bounded-energy jets of the smooth lifts. -/
def traceLiftJets (Γ : Set M) : traceLifts (m := m) Γ →ₗ[ℂ] Lp (Jet (m + 1)) 2 μ where
  toFun v := (𝒜.memLp_jet (μ := μ) v.2.1).toLp _
  map_add' v w := by
    rw [← MemLp.toLp_add]
    exact MemLp.toLp_congr _ _ (Eventually.of_forall fun x => 𝒜.jet_add v.2.1 w.2.1 x)
  map_smul' c v := by
    rw [RingHom.id_apply, ← MemLp.toLp_const_smul]
    exact MemLp.toLp_congr _ _ (Eventually.of_forall fun x => 𝒜.jet_smul v.2.1 c x)

private theorem coe_traceLiftJets {Γ : Set M} (v : traceLifts (m := m) Γ) :
    (traceLiftJets 𝒜 μ Γ v : M → Jet (m + 1)) =ᵐ[μ] 𝒜.jet v (dform v) :=
  MemLp.coeFn_toLp (𝒜.memLp_jet (μ := μ) v.2.1)

set_option maxHeartbeats 1200000 in
set_option linter.style.haveILetI false in
/-- The admissibility correction takes place in the finite-dimensional Fredholm cokernel.
The hypothesis supplies the lift approximation in the energy norm. -/
theorem admissible_approx_of_lift_approx {g : Metric (m + 1) M} (hμ : MetricVolume g μ)
    {A : Form (m + 1) M} (hA : SmoothForm A) {q u : M → ℂ} (hq : MemLp q ⊤ μ)
    {Du : Form (m + 1) M} {Γ Γ₀ : Set M}
    (hu : H2Sol g μ A q Γ₀ u Du)
    (hJ : MemLp (𝒜.jet u Du) 2 μ)
    (ha : ∃ a : ℕ → traceLifts (m := m) Γ,
      Tendsto (fun k => traceLiftJets 𝒜 μ Γ (a k)) atTop (𝓝 (hJ.toLp _))) :
    ∃ (w : ℕ → M → ℂ) (Dw : ℕ → Form (m + 1) M) (h : ℕ → M → ℂ),
      (∀ k, SolutionWithTrace g μ Γ A q (w k) (Dw k) (h k)) ∧
      Tendsto (fun k => eLpNorm (w k - u) 2 μ) atTop (𝓝 0) := by
  obtain ⟨Λ, hco⟩ := 𝒜.exists_coeffs g hA hq
  let X := Lp (Jet (m + 1)) 2 μ
  let H := 𝒜.H μ
  let Y := H →L[ℂ] ℂ
  letI : NormedAddCommGroup Y := inferInstanceAs (NormedAddCommGroup (↥(𝒜.H μ) →L[ℂ] ℂ))
  letI : NormedSpace ℂ Y := inferInstanceAs (NormedSpace ℂ (↥(𝒜.H μ) →L[ℂ] ℂ))
  let B : X →L[ℂ] Y := hco.Bt.bilinearComp (ContinuousLinearMap.id ℂ X) H.subtypeL
  have hG : ∀ z : H, cG (m := m) Λ * ‖z‖ ^ 2 ≤
      (hco.BH z (𝒜.σ μ z)).re + CG (m := m) Λ (eLpNorm q ⊤ μ).toReal * ‖KH 𝒜 μ z‖ ^ 2 :=
    fun z => hco.garding (z : X)
  have hΛinv (x i j) := (hco.hΛ x i j).2.1
  have hK := 𝒜.isCompactOperator_KH hμ (manifoldRellich g hμ) hΛinv
  obtain ⟨r, -, z, -, -, -, hz, -, -, hsolv⟩ :=
    bilinear_fredholm_alternative (𝒜.σ μ) (𝒜.σ_σ μ) hco.BH (KH 𝒜 μ)
      hK hco.cG_pos hco.CG_nonneg hG
  let E : Y →L[ℂ] (Fin r → ℂ) := ContinuousLinearMap.pi fun i => ContinuousLinearMap.apply ℂ ℂ (z i)
  have hR : (LinearMap.range (hco.BH : H →ₗ[ℂ] Y) : Set Y) = ⋂ i, {ℓ | ℓ (z i) = 0} := by
    ext ℓ
    change (∃ a : H, hco.BH a = ℓ) ↔ _
    simpa only [mem_iInter, mem_ofPred_eq, DFunLike.ext_iff] using hsolv ℓ
  have hRclosed : IsClosed (LinearMap.range (hco.BH : H →ₗ[ℂ] Y) : Set Y) := by
    rw [hR]
    exact isClosed_iInter fun i => isClosed_eq (ContinuousLinearMap.apply ℂ ℂ (z i)).continuous
      continuous_const
  let x : X := hJ.toLp _
  have hBtest {v : M → ℂ} {Dv : Form (m + 1) M} {a : X}
      (hAE : (a : M → Jet (m + 1)) =ᵐ[μ] 𝒜.jet v Dv) (φ : testSub m M) :
      B a ⟨𝒜.ι μ φ, 𝒜.ι_mem_H μ φ⟩ = greenPair g μ A q v Dv φ := by
    rw [𝒜.greenPair_eq g μ]
    exact integral_congr_ae ((hAE.and (𝒜.coeFn_ι μ φ)).mono fun y hy => by
      change 𝒜.Epw g A q y (a y) (𝒜.ι μ φ y) = _
      rw [hy.1, hy.2])
  have hx : B x = 0 := DFunLike.coe_injective (H_ext 𝒜 μ (B x).continuous continuous_const fun φ =>
    (hBtest hJ.coeFn_toLp φ).trans (hu.2 _ φ.2.1 φ.2.2))
  obtain ⟨a, ha⟩ := ha
  let D : Submodule ℂ X := LinearMap.range (traceLiftJets 𝒜 μ Γ)
  let P : X →L[ℂ] (Fin r → ℂ) := E.comp B
  have hP (y : X) (hy : P y = 0) :
      B y ∈ LinearMap.range (hco.BH : H →ₗ[ℂ] Y) := by
    change B y ∈ (LinearMap.range (hco.BH : H →ₗ[ℂ] Y) : Set Y)
    rw [hR, mem_iInter]
    exact fun i => congrFun (show E (B y) = 0 from hy) i
  have hxP : P x = 0 := by change E (B x) = 0; rw [hx, map_zero]
  let a₀ : ℕ → X := fun k => traceLiftJets 𝒜 μ Γ (a k)
  have haD (k : ℕ) : a₀ k ∈ D := LinearMap.mem_range_self _ (a k)
  have hat : Tendsto a₀ atTop (𝓝 x) := ha
  obtain ⟨b, hb, hbl⟩ := exists_compatible_approximants D P hxP a₀ haD hat
  let L : H →L[ℂ] Y := hco.BH
  let R : Submodule ℂ Y := LinearMap.range (L : H →ₗ[ℂ] Y)
  have : CompleteSpace R := hRclosed.completeSpace_coe
  have hsurj : Function.Surjective (L.rangeRestrict : H →L[ℂ] R) :=
    fun ⟨y, x, hx⟩ => ⟨x, Subtype.ext hx⟩
  obtain ⟨C, -, hpre⟩ := ContinuousLinearMap.exists_preimage_norm_le (σ := RingHom.id ℂ) (σ' := RingHom.id ℂ) (E := H) (F := R) L.rangeRestrict hsurj
  let ρ (k : ℕ) : R := ⟨-B (b k), R.neg_mem (hP _ (hb k).2)⟩
  choose c hc hcb using fun k => hpre (ρ k)
  have hbc (k : ℕ) : L (c k) = -B (b k) := congrArg Subtype.val (hc k)
  have hcl : Tendsto c atTop (𝓝 0) := by
    have hρ : Tendsto ρ atTop (𝓝 0) := by
      apply tendsto_subtype_rng.2
      change Tendsto (fun k => -B (b k)) atTop (𝓝 0)
      simpa only [hx, neg_zero, Function.comp_apply] using (B.continuous.continuousAt.tendsto.comp hbl).neg
    apply tendsto_zero_iff_norm_tendsto_zero.2
    refine squeeze_zero (fun _ => norm_nonneg _) hcb ?_
    simpa only [Function.comp_apply, norm_zero, mul_zero] using tendsto_const_nhds.mul
      (f := fun _ : ℕ => C) (continuous_norm.continuousAt.tendsto.comp hρ)
  choose v hv using fun k => (hb k).1
  let uC (k : ℕ) := uOf (c k : X)
  let DuC (k : ℕ) := 𝒜.DuOf (c k : X)
  let w (k : ℕ) := uC k + (v k : M → ℂ)
  let Dw (k : ℕ) : Form (m + 1) M := fun y => DuC k y + dform (v k : M → ℂ) y
  have hw (k) : H1Zero (uC k) (DuC k) := 𝒜.h1Zero_of_mem_H hμ hΛinv (c k).2
  have he (k) (φ : testSub m M) : greenPair g μ A q (w k) (Dw k) φ = 0 := by
    let t := (⟨𝒜.ι μ φ, 𝒜.ι_mem_H μ φ⟩ : H)
    have hjet : (fun y => (𝒜.jet (w k) (Dw k) y)) =ᵐ[μ] ⇑(b k + (c k : X)) := by
      filter_upwards [Lp.coeFn_add (b k) (c k : X),
        (hv k ▸ coe_traceLiftJets 𝒜 μ (v k))] with y hsub hb
      rw [hsub, Pi.add_apply, hb, ← 𝒜.jet_of]
      ext o
      cases o <;> simp [jet, jetAt, w, Dw, uC, DuC, add_comm]
    have hz := congrArg (fun l : Y => l t) (hbc k)
    rw [← hBtest hjet.symm φ, map_add, _root_.add_apply]
    change B (b k) t + L (c k) t = 0
    rw [hz]
    exact add_neg_cancel _
  refine ⟨w, Dw, fun k => v k, fun k => ⟨(v k).2, ?_, fun φ hφ hφ₀ => he k ⟨φ, hφ, hφ₀⟩⟩, ?_⟩
  · exact h2Trace_of_weak_lift hμ hA hq (hw k) (v k).2.1 (fun φ hφ hφ₀ => he k ⟨φ, hφ, hφ₀⟩)
  · have hcX : Tendsto (fun k => (c k : X)) atTop (𝓝 0) := by
      change Tendsto (H.subtypeL ∘ c) atTop (𝓝 0)
      simpa only [map_zero] using H.subtypeL.continuous.continuousAt.tendsto.comp hcl
    have hW : Tendsto (fun k => valLp μ (b k + (c k : X))) atTop (𝓝 (valLp μ x)) := by
      have h := hbl.add hcX
      rw [add_zero] at h
      exact (valLp μ).continuous.continuousAt.tendsto.comp h
    rw [Lp.tendsto_Lp_iff_tendsto_eLpNorm'] at hW
    refine hW.congr fun k => eLpNorm_congr_ae ?_
    filter_upwards [coeFn_valLp (b k + (c k : X)), coeFn_valLp x,
      Lp.coeFn_add (b k) (c k : X), (hv k ▸ coe_traceLiftJets 𝒜 μ (v k)), hJ.coeFn_toLp]
      with y h₁ h₂ h₃ h₄ h₅
    change valLp μ (b k + (c k : X)) y - valLp μ x y = w k y - u y
    rw [h₁, h₂, h₃, Pi.add_apply, h₄, h₅]
    simp [jet, jetAt, w, uC, uOf, sub_eq_add_neg, add_comm]

/-- E2. Approximate the specified solution by solutions with smooth supported trace.
The corrections are chosen on the closed Fredholm range and tend to zero. -/
theorem admissibleApprox (n : ℕ) [NeZero n] (N : Type*) [TopologicalSpace N]
    [ChartedSpace (EuclideanHalfSpace n) N] : admissibleApproxStmt n N := by
  intro _ _ _ _ _ _ g μ hμ A hA q hq Γ hΓ Γ₀ hΓ₀ hsub u Du hu
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 :=
    ⟨n - 1, (Nat.succ_pred_eq_of_ne_zero (NeZero.ne n)).symm⟩
  have := hμ.isFiniteMeasure
  obtain ⟨𝒜⟩ := exists_finAtlas (n := m + 1) (M := N)
  obtain ⟨Λ, hco⟩ := 𝒜.exists_coeffs g hA hq
  have hJ := SmoothDens.memLp_atlas_jet 𝒜 hμ (fun p => (hu.1 p).1)
    (fun p i => ((hu.1 p).2.1 i).1.1)
  obtain ⟨v, hv, hconv⟩ := SmoothDens.supported_lift_density hμ hΓ hΓ₀ hsub hu
  let w (k : ℕ) : traceLifts (m := m) Γ := ⟨v k, hv k⟩
  refine admissible_approx_of_lift_approx 𝒜 μ hμ hA hq hu hJ ⟨w, ?_⟩
  let B : ℝ := 1 + ((m + 1 : ℕ) : ℝ) * Λ
  let L : ℕ → ℝ≥0∞ := fun k => ∫⁻ x, ‖𝒜.jet (v k) (dform (v k)) x - 𝒜.jet u Du x‖ₑ ^ 2 ∂μ
  have hLb (k) : L k ≤ ENNReal.ofReal B * ∫⁻ x, ENNReal.ofReal (‖v k x - u x‖ ^ 2 +
      formNormSq g (fun x => dform (n := m + 1) (v k) x - Du x) x) ∂μ := by
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_mono fun x => ?_
    have hB : 0 ≤ B := by dsimp [B]; positivity [hco.hΛ1]
    rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _), ← ENNReal.ofReal_mul hB]
    exact ENNReal.ofReal_le_ofReal
      (𝒜.norm_sq_jet_sub_le g (fun x i j => (hco.hΛ x i j).1) u (v k) Du (dform (v k)) x)
  have hL : Tendsto L atTop (𝓝 0) := by
    have hl := ENNReal.Tendsto.const_mul (a := ENNReal.ofReal B) hconv (Or.inr ENNReal.ofReal_ne_top)
    rw [mul_zero] at hl
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hl (fun _ => bot_le) hLb
  rw [Lp.tendsto_Lp_iff_tendsto_eLpNorm']
  have hc (k) : eLpNorm (⇑(traceLiftJets 𝒜 μ Γ (w k)) - ⇑(hJ.toLp _)) 2 μ = L k ^ (1 / (2 : ℝ)) := by
    rw [eLpNorm_congr_ae ((coe_traceLiftJets 𝒜 μ (w k)).sub hJ.coeFn_toLp),
      eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num)
        ((𝒜.memLp_jet (μ := μ) (hv k).1).aestronglyMeasurable.sub hJ.aestronglyMeasurable)]
    simp [L]
  simp only [hc]
  have hl := (ENNReal.continuous_rpow_const (y := 1 / (2 : ℝ))).tendsto 0 |>.comp hL
  simpa [Function.comp_def, ENNReal.zero_rpow_of_pos (show (0 : ℝ) < 1 / 2 by norm_num)] using hl

#print axioms admissibleApprox

end LocalCalderon.Global.ElectricCap
