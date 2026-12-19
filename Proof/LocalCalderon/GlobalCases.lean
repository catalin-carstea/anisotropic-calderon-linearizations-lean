module
public import Proof.LocalCalderon.GlobalAssembly
public import Proof.LocalCalderon.CollarF2EnergyInput
public import Proof.LocalCalderon.CollarF1SmoothReduction
import Proof.LocalCalderon.ENodeCaseIIIWeak
import Proof.LocalCalderon.GlobalG11Green
import Proof.LocalCalderon.GlobalG11K0
import Proof.LocalCalderon.GlobalElectricK0
import Proof.LocalCalderon.GlobalElectricK0Cross
import Proof.LocalCalderon.GlobalElectricContact
import Proof.LocalCalderon.GlobalG2
import Proof.LocalCalderon.GlobalCap
import Proof.LocalCalderon.GlobalCapMetric
import Proof.LocalCalderon.GlobalCapPotential
import Proof.LocalCalderon.GlobalCapForm
import Proof.LocalCalderon.GlobalCapVolume
import Proof.LocalCalderon.GlobalPatchCapExt
import Proof.LocalCalderon.GlobalPatchReg
import Proof.LocalCalderon.GlobalG10a
import Proof.LocalCalderon.GlobalG10
import Proof.LocalCalderon.GlobalT1Final
import Proof.LocalCalderon.GlobalCapTensorMain
import Proof.LocalCalderon.GlobalN0Gauge

/-! The global case assembly with the integrated geometric and analytic nodes. -/

public section
noncomputable section
namespace LocalCalderon.Global
open MeasureTheory
open scoped ContDiff Manifold ENNReal

variable {n : ℕ} [NeZero n]
  {M : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
  [ChartedSpace (EuclideanHalfSpace n) M] [IsManifold (𝓡∂ n) ∞ M]
  [MeasurableSpace M] [BorelSpace M]

theorem productDensity_of_local_case
    (hIII : Thm21.Thm21III n)
    (hE3 : capPairStmt n M)
    :
    ∀ (_hn : 2 ≤ n) (g : Metric n M) (μ : Measure M)
      (_hμ : MetricVolume g μ) (Γ : Set M) (_hΓ : Patch n Γ)
      (A₁ A₂ : Form n M) (_h₁ : SmoothForm A₁) (_h₂ : SmoothForm A₂)
      (q₁ q₂ : M → ℂ) (_hq₁ : MemLp q₁ ⊤ μ) (_hq₂ : MemLp q₂ ⊤ μ)
      (f : M → ℂ) (_hf : MemLp f 2 μ),
      ProductAnnihilator g μ Γ A₁ A₂ q₁ q₂ f → f =ᵐ[μ] 0 :=
  Assembly.productDensity_of_nodes (M := M) hIII pullMetric_smoothElliptic patch_regularity
    (exists_metricVolume n M) (boundary_null n M) (dirichlet_solvable n M) G11.exists_isGreen
    (Cap.disjoint_range n M) (exists_cap n M) (exists_capMetric n M) (exists_capForm n M) (capVolume n M) (memLp_capExt n M)
    (CapPotential.exists_capPotential n M) hE3 G11.K0_exists ElectricK0.K0_vanish (ElectricContact.touching_contact n M) ElectricK0.thm21III_cross

theorem productDensity_of_weak_energy
    (hEnergy : Thm21.Geom.Trace.WeakProductEnergy n) (hE3 : capPairStmt n M) :
    ∀ (_hn : 2 ≤ n) (g : Metric n M) (μ : Measure M)
      (_hμ : MetricVolume g μ) (Γ : Set M) (_hΓ : Patch n Γ)
      (A₁ A₂ : Form n M) (_h₁ : SmoothForm A₁) (_h₂ : SmoothForm A₂)
      (q₁ q₂ : M → ℂ) (_hq₁ : MemLp q₁ ⊤ μ) (_hq₂ : MemLp q₂ ⊤ μ)
      (f : M → ℂ) (_hf : MemLp f 2 μ),
      ProductAnnihilator g μ Γ A₁ A₂ q₁ q₂ f → f =ᵐ[μ] 0 :=
  productDensity_of_local_case (Thm21.Geom.local_caseIII_of_weak_product_energy hEnergy) hE3

theorem productDensity_of_smooth_energy
    (hEnergy : Thm21.Geom.Energy.SmoothProductEnergy n) (hE3 : capPairStmt n M) :
    ∀ (_hn : 2 ≤ n) (g : Metric n M) (μ : Measure M)
      (_hμ : MetricVolume g μ) (Γ : Set M) (_hΓ : Patch n Γ)
      (A₁ A₂ : Form n M) (_h₁ : SmoothForm A₁) (_h₂ : SmoothForm A₂)
      (q₁ q₂ : M → ℂ) (_hq₁ : MemLp q₁ ⊤ μ) (_hq₂ : MemLp q₂ ⊤ μ)
      (f : M → ℂ) (_hf : MemLp f 2 μ),
      ProductAnnihilator g μ Γ A₁ A₂ q₁ q₂ f → f =ᵐ[μ] 0 :=
  productDensity_of_weak_energy (Thm21.Geom.Energy.weak_product_energy_of_smooth hEnergy) hE3

theorem metricKernel_of_local_case
    (hII : Thm21.Thm21II n)
    (hT10 : maximal_fieldStmt n M) (hT11 : contact_harmonic_dataStmt n M)
    (hT12 : field_H1_tangentStmt n M) (hT13 : field_pullbackStmt n M)
    (hT14 : field_vanish_patchStmt n M) :
    ∀ (_hn : 3 ≤ n) (g : Metric n M) (μ : Measure M)
      (_hμ : MetricVolume g μ) (Γ : Set M) (_hΓ : Patch n Γ)
      (k : Tensor n M) (_hk : SymmetricL2 k),
      Invisible g μ Γ k ↔ WeakGauge g Γ k :=
  Assembly.metricKernel_of_nodes (M := M) hII pullMetric_smoothElliptic (exists_metricVolume n M)
    (dirichletInjective_laplace n M) G11.exists_isGreen patchOp_zero (exists_cap n M) (exists_capMetric n M)
    (invisible_of_weakGauge n M) (exists_capTensor n M) hT10 hT11 hT12 hT13 hT14

variable {N : Type*} [TopologicalSpace N] [T2Space N] [CompactSpace N] [ConnectedSpace N]
  [ChartedSpace (EuclideanHalfSpace n) N] [IsManifold (𝓡∂ n) ∞ N]
  [MeasurableSpace N] [BorelSpace N]

theorem nonlinear_of_local_case
    (hI : Thm21.Thm21I n)
    (hN1 : boundary_determinationStmt n M N)
    (hN2 : exists_preEnlargedStmt n M N) (hN3 : capGreenAgreementStmt n M N)
    (hN4 : exists_maximalMatchStmt n M N) (hN6 : contact_balanced_dataStmt n M N)
    (hN7 : match_boundary_smoothStmt n M N) (hN10 : gauges_of_matchStmt n M N) :
    ∀ (_hn : 3 ≤ n) (g : Metric n M) (g' : Metric n N) (μ : Measure M) (ν : Measure N)
      (_hμ : MetricVolume g μ) (_hν : MetricVolume g' ν)
      (Γ : Set M) (Δ : Set N) (_hΓ : Patch n Γ) (_hΔ : Patch n Δ)
      (ι : M → N) (_hι : PatchMap n Γ Δ ι)
      (A : Form n M) (A' : Form n N) (_hA : SmoothForm A) (_hA' : SmoothForm A')
      (q : M → ℂ) (q' : N → ℂ)
      (_hq : ContMDiff (𝓡∂ n) 𝓘(ℝ, ℂ) ∞ q) (_hq' : ContMDiff (𝓡∂ n) 𝓘(ℝ, ℂ) ∞ q'),
      DataInclusion g g' μ ν Γ Δ ι A A' q q' ↔ Gauges g g' Γ ι A A' q q' :=
  Assembly.nonlinear_of_nodes (M := M) (N := N) hI G11.exists_isGreen G11.exists_isGreen dataInclusion_gauge_congr
    hN1 hN2 hN3 hN4 hN6 hN7 hN10

end LocalCalderon.Global
