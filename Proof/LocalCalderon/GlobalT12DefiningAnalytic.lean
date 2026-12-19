module

public import Proof.LocalCalderon.GlobalT5
import TauCeti.Geometry.Manifold.PartitionOfUnity.Compact
public import Proof.LocalCalderon.GlobalT6
import Proof.LocalCalderon.GaugeSufficiencyLaplace
import Proof.LocalCalderon.GlobalG6Main
import Proof.LocalCalderon.GlobalT1FormLocal
import Proof.LocalCalderon.GlobalT1DivChart
import Proof.LocalCalderon.GlobalG6Coeff
public import Proof.LocalCalderon.GlobalT12DefiningHopf
import Mathlib

@[expose] public section
noncomputable section
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false

open Set MeasureTheory Filter
open scoped ContDiff Manifold Topology Bundle

namespace LocalCalderon.Global.T12

variable {n : ℕ} [NeZero n] {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace n) M] [IsManifold (𝓡∂ n) ∞ M]
  [T2Space M] [CompactSpace M] [ConnectedSpace M] [MeasurableSpace M] [BorelSpace M]

local notation "J" => 𝓡∂ n
local notation "Rr" => 𝓘(ℝ, ℝ)

omit [CompactSpace M] [ConnectedSpace M] [MeasurableSpace M] [BorelSpace M] in
theorem exists_definition_source {E₀ : Set M} (hE₀ : IsOpen E₀) (hne : E₀.Nonempty) :
    ∃ α : M → ℝ, ContMDiff J Rr ∞ α ∧ HasCompactSupport α ∧ tsupport α ⊆ E₀ ∧
      (∀ x, 0 ≤ α x) ∧ α ≠ 0 := by
  obtain ⟨p, hp⟩ := hne
  obtain ⟨χ, hχs, hχ1, hχc, hχE, hχI⟩ :=
    isCompact_singleton.exists_contMDiff_one_nhds_tsupport_subset J
      hE₀ (singleton_subset_iff.mpr hp)
  refine ⟨χ, hχs, hχc, hχE, fun x => (hχI x).1, ?_⟩
  have he : ∀ᶠ x in nhds p, χ x = 1 := by simpa only [nhdsSet_singleton] using hχ1
  have hp1 : χ p = 1 := Filter.EventuallyEq.eq_of_nhds (g := fun _ : M => (1 : ℝ)) he
  intro h
  simp [h] at hp1

theorem exists_definition_solution {g : Metric n M} {μ : Measure M} (hμ : MetricVolume g μ)
    (hb : ((J).boundary M).Nonempty) {E₀ : Set M} (hE₀ : IsOpen E₀) (hne : E₀.Nonempty) :
    ∃ α t : M → ℝ, ContMDiff J Rr ∞ α ∧ HasCompactSupport α ∧ tsupport α ⊆ E₀ ∧
      (∀ x, 0 ≤ α x) ∧ α ≠ 0 ∧ LaplaceSol g μ α t := by
  obtain ⟨α, hs, hc, hE, hn, hne⟩ := exists_definition_source (n := n) hE₀ hne
  obtain ⟨t, ht, -⟩ := exists_laplaceSol n M hμ hb hs
  exact ⟨α, t, hs, hc, hE, hn, hne, ht⟩


section ChartEquation

variable {m : ℕ} {N : Type*} [TopologicalSpace N]
  [ChartedSpace (EuclideanHalfSpace (m + 1)) N] [IsManifold (𝓡∂ (m + 1)) ∞ N]
  [T2Space N] [CompactSpace N] [MeasurableSpace N] [BorelSpace N]

local notation "Jn" => 𝓡∂ (m + 1)

def principal (g : Metric (m + 1) N) (p : N) (y : E (m + 1)) :
    Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ :=
  Real.sqrt (coeff g p y).det • (coeff g p y)⁻¹

def drift (g : Metric (m + 1) N) (p : N) (y : E (m + 1)) : E (m + 1) :=
  ∑ j, (∑ i, fderiv ℝ (fun z => principal g p z i j) y (axis i)) • axis j

theorem principal_contDiffOn (g : Metric (m + 1) N) (p : N) (i j : Fin (m + 1)) :
    ContDiffOn ℝ ∞ (fun y => principal g p y i j) (extChartAt Jn p).target := by
  exact (G6.sqrtDet_contDiffOn g p).mul (G6.coeffInv_contDiffOn g p i j)

theorem principal_posDef (g : Metric (m + 1) N) (p : N) {y : E (m + 1)}
    (hy : y ∈ (extChartAt Jn p).target) : (principal g p y).PosDef :=
  (coeff_posDef g p hy).inv.smul (Real.sqrt_pos.2 (coeff_det_pos g p hy))

theorem chart_deriv (p : N) {u : N → ℝ} (hu : ContMDiff Jn Rr ∞ u)
    {y : E (m + 1)} (hy : y ∈ interior (extChartAt Jn p).target) (j : Fin (m + 1)) :
    fderiv ℝ (u ∘ (extChartAt Jn p).symm) y (axis j) =
      (show ℝ from mfderiv Jn Rr u ((extChartAt Jn p).symm y) (frame p y j)) := by
  exact T1Form.fderiv_read_axis hu p hy j

theorem chart_laplace (g : Metric (m + 1) N) (p : N) {u : N → ℝ}
    (hu : ContMDiff Jn Rr ∞ u) {y : E (m + 1)}
    (hy : y ∈ interior (extChartAt Jn p).target) :
    let v := u ∘ (extChartAt Jn p).symm
    (∑ i, ∑ j, principal g p y i j *
      fderiv ℝ (fderiv ℝ v) y (axis i) (axis j)) + fderiv ℝ v y (drift g p y) =
      Real.sqrt (coeff g p y).det * T6.lap g u ((extChartAt Jn p).symm y) := by
  let := g.rb
  have := g.isContinuousRiemannianBundle
  have := g.isContMDiffRiemannianBundle_one
  have := g.isContMDiffRiemannianBundle
  let e := extChartAt Jn p
  let v := u ∘ e.symm
  have hyT : y ∈ e.target := interior_subset hy
  have hn : interior e.target ∈ 𝓝 y := isOpen_interior.mem_nhds hy
  have hr : range Jn ∈ 𝓝 y := mem_of_superset hn
    (interior_subset.trans (extChartAt_target_subset_range p))
  have hv : ContDiffAt ℝ ∞ v y :=
    ((T1Form.contDiffOn_read hu p).mono interior_subset).contDiffAt hn
  have hY : ContMDiff Jn (Jn).tangent ∞ (T% (fun x => grad g u x)) := by
    simpa only [grad_eq_mgradient] using TauCeti.Manifold.contMDiff_mgradient_infty (I := Jn) hu
  have hsum := sum_fderivWithin_metricFlux g p hY hyT
  simp only [fderivWithin_of_mem_nhds hr] at hsum
  have hf (i : Fin (m + 1)) : metricFlux g p (fun x => grad g u x) i =ᶠ[𝓝 y]
      (fun z => ∑ j, principal g p z i j * fderiv ℝ v z (axis j)) := by
    filter_upwards [hn] with z hz
    have hzT := interior_subset hz
    unfold metricFlux
    rw [Module.Basis.chartFlux_apply_of_mem _ _ _ hzT, stdDensity_eq_sqrt_det_coeff g p hzT]
    change Real.sqrt (coeff g p z).det * frameCoeff p (grad g u) i (e.symm z) = _
    erw [frameCoeff_grad g u p hzT i]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [chart_deriv p hu hz j]
    simp only [principal, Matrix.smul_apply, smul_eq_mul]
    ring
  have hfd (i : Fin (m + 1)) :
      fderiv ℝ (metricFlux g p (fun x => grad g u x) i) y (axis i) =
        ∑ j, (fderiv ℝ (fun z => principal g p z i j) y (axis i) * fderiv ℝ v y (axis j) +
          principal g p y i j * fderiv ℝ (fderiv ℝ v) y (axis i) (axis j)) := by
    rw [(hf i).fderiv_eq, fderiv_fun_sum]
    · simp only [_root_.sum_apply]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hd := (hv.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)
      rw [fderiv_fun_mul
        ((((principal_contDiffOn g p i j).mono interior_subset).contDiffAt hn).differentiableAt (by simp))
        (hd.clm_apply (differentiableAt_const _)), fderiv_clm_apply hd (differentiableAt_const _)]
      simp
      ring
    · intro j _
      apply DifferentiableAt.mul
      · exact ((((principal_contDiffOn g p i j).mono interior_subset).contDiffAt hn).differentiableAt (by simp))
      · exact ((hv.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)).clm_apply
          (differentiableAt_const _)
  simp_rw [hfd, Finset.sum_add_distrib] at hsum
  dsimp only
  rw [T6.lap, TauCeti.Manifold.laplaceBeltrami_def]
  have hg : grad g u = TauCeti.Manifold.mgradient Jn u := funext (grad_eq_mgradient g u)
  rw [← hg]
  rw [← hsum]
  unfold drift
  simp only [map_sum, map_smul, smul_eq_mul]
  rw [add_comm]
  congr 1
  simp_rw [Finset.sum_mul]
  exact Finset.sum_comm

theorem chart_uniform_coefficients (g : Metric (m + 1) N) (p : N)
    {K : Set (E (m + 1))} (hc : IsCompact K) (hK : K ⊆ (extChartAt Jn p).target) :
    ∃ lam > 0, ∃ Λ β : ℝ,
      (∀ y ∈ K, ∀ ξ : E (m + 1), lam * ‖ξ‖ ^ 2 ≤ (principal g p y).toQuadraticForm' ξ) ∧
      (∀ y ∈ K, (principal g p y).trace ≤ Λ) ∧
      ∀ y ∈ K ∩ interior (extChartAt Jn p).target, ‖drift g p y‖ ≤ β := by
  have hcont : ContinuousOn (principal g p) K :=
    continuousOn_pi.2 fun i => continuousOn_pi.2 fun j =>
      ((principal_contDiffOn g p i j).mono hK).continuousOn
  obtain ⟨lam, Λ, hE⟩ := TauCeti.PDE.exists_uniformlyEllipticOn_of_isCompact_of_posDef
    hc hcont (fun x hx => principal_posDef g p (hK hx))
  have hT := extChartAt_target_eq_inter (m := m) (M := N) p
  let b (y : E (m + 1)) :=
    ∑ j, (∑ i, fderivWithin ℝ (fun z => principal g p z i j) (range Jn) y (axis i)) • axis j
  have hb : ContinuousOn b (extChartAt Jn p).target := by
    apply continuousOn_finsetSum
    intro j _
    have hcj : ContinuousOn (fun y => ∑ i, fderivWithin ℝ
        (fun z => principal g p z i j) (range Jn) y (axis i)) (extChartAt Jn p).target :=
      continuousOn_finsetSum _ fun i _ =>
        (contDiffOn_dpart_real hT (principal_contDiffOn g p i j) i).continuousOn
    exact hcj.smul continuousOn_const
  obtain ⟨β, hβ⟩ := hc.exists_bound_of_continuousOn (hb.mono hK)
  refine ⟨lam, (TauCeti.PDE.uniformlyEllipticOn_iff.mp hE).1, (Fintype.card (Fin (m + 1)) : ℝ) * Λ, β, (fun _ hy => hE.lower_bound hy), (fun _ hy => hE.trace_le hy), fun y hy => ?_⟩
  have hr : range Jn ∈ 𝓝 y := mem_of_superset (mem_interior_iff_mem_nhds.mp hy.2)
    (extChartAt_target_subset_range p)
  have hdb : drift g p y = b y := by simp only [drift, b, fderivWithin_of_mem_nhds hr]
  rw [hdb]
  exact hβ y hy.1

end ChartEquation

end LocalCalderon.Global.T12
