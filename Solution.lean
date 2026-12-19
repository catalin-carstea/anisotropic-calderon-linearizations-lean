module
import Proof.LocalCalderon.CollarF1RadialBounds
import Proof.LocalCalderon.GlobalT11ContactCaller
import Proof.LocalCalderon.CollarF1BulkAssembly
import Proof.LocalCalderon.CollarF1CurrentGeometry
import Proof.LocalCalderon.CollarF1PrincipalEnergy
import Proof.LocalCalderon.CollarF1WeakLocalize
import Proof.LocalCalderon.ENodeCaseIIIWeak
import Proof.LocalCalderon.CollarF1ProductDivergence
import Proof.LocalCalderon.CollarF2CaseIII
import Proof.LocalCalderon.CollarF1FiberTest
import Proof.LocalCalderon.CollarF1Conjugation
import Proof.LocalCalderon.CollarF1ProductCoeff
import Proof.LocalCalderon.ENodeSetupIIIChart
import Proof.LocalCalderon.CollarF1RadialTest
import Proof.LocalCalderon.CollarF2WeakPulse
import Proof.LocalCalderon.CollarF1IndexAlgebra
import Proof.LocalCalderon.CollarF1Scale
import Proof.LocalCalderon.ENodeSetupIII
import Proof.LocalCalderon.CollarF1RadialIdentity
import Proof.LocalCalderon.CollarF1ProductMetric
import Proof.LocalCalderon.CollarF2OuterEnergy
import Proof.LocalCalderon.CollarD5Spheres
import Proof.LocalCalderon.GlobalCases
import Proof.LocalCalderon.CollarF1PrincipalProof
import Proof.LocalCalderon.CollarF1ConjugateCaller
import Proof.LocalCalderon.GlobalElectricCapPair
import Proof.LocalCalderon.CollarF2TraceTransfer
import Proof.LocalCalderon.CollarF2Comm
import Proof.LocalCalderon.CollarF2TransitionSource
import Proof.LocalCalderon.CollarF1Radial
import Proof.LocalCalderon.CollarD5FrontFamily
import Proof.LocalCalderon.CollarF2Preparation
import Proof.LocalCalderon.CollarF2SmoothAnnulusCaller
import Proof.LocalCalderon.ENodeC8Prep
import Proof.LocalCalderon.CollarD5PolarRay
import Proof.LocalCalderon.GlobalG11Partial
import Proof.LocalCalderon.GlobalG11Finish
import Proof.LocalCalderon.CollarF2MetricFlux
import Proof.LocalCalderon.CollarF2NormalizedOp
import Proof.LocalCalderon.CollarF2Pulse
import Proof.LocalCalderon.CollarD5Shoot
import Proof.LocalCalderon.CollarF2SmoothTest
import Proof.LocalCalderon.CollarD5Seed
import Proof.LocalCalderon.GlobalG11Assemble
import Proof.LocalCalderon.GlobalG11Near
import Proof.LocalCalderon.CollarF2EnergyInput
import Proof.LocalCalderon.CollarF2Caller
import Proof.LocalCalderon.CollarF2OuterReduce
import Proof.LocalCalderon.CollarF2Source
import Proof.LocalCalderon.CollarF2Domains
import Proof.LocalCalderon.ENodeC8UniformPlan
import Proof.LocalCalderon.ENodeC8StartPlan
import Proof.LocalCalderon.ENodeC8Assembly
import Proof.LocalCalderon.GlobalG11Local
import Proof.LocalCalderon.GlobalG11Uniq
import Proof.LocalCalderon.CollarD5IndexGap
import Proof.LocalCalderon.CollarD5Dual
public import Proof.LocalCalderon.Magnetic
public import Proof.LocalCalderon.Tensor
import Proof.LocalCalderon.Frames
import Proof.LocalCalderon.Sobolev
import Proof.LocalCalderon.Volume
import Proof.LocalCalderon.UCP
import Proof.LocalCalderon.Divergence
import Proof.LocalCalderon.DirichletDefs
import Proof.LocalCalderon.DirichletAbstract
import Proof.LocalCalderon.WeakGreen
import Proof.LocalCalderon.TransportDefs
import Proof.LocalCalderon.Thm21Defs
import Proof.LocalCalderon.Rellich
import Proof.LocalCalderon.GaugeSufficiency
import Proof.LocalCalderon.Thm21Leaves
import Proof.LocalCalderon.GaugeInclusion
import Proof.LocalCalderon.Thm21CrossHilbert
import Proof.LocalCalderon.Thm21CrossEnergy
import Proof.LocalCalderon.Thm21CrossLimit
import Proof.LocalCalderon.DirichletMain
import Proof.LocalCalderon.InteriorH2
import Proof.LocalCalderon.ProductUCP
import Proof.LocalCalderon.Thm21Carleman
import Proof.LocalCalderon.Thm21Cross
import Proof.LocalCalderon.ScaleChoice
import Proof.LocalCalderon.GreenJoint
import Proof.LocalCalderon.PropGermC4Bridge
import Proof.LocalCalderon.PropGermWeights
import Proof.LocalCalderon.PropGermBalance
import Proof.LocalCalderon.CollarD1Radius
import Proof.LocalCalderon.CollarCurvInv
import Proof.LocalCalderon.GreenWkpGain
import Proof.LocalCalderon.CollarD1Elem
import Proof.LocalCalderon.CollarBridge
import Proof.LocalCalderon.CollarCurv
import Proof.LocalCalderon.CollarCurvMetric
import Proof.LocalCalderon.CollarBridge2
import Proof.LocalCalderon.CollarBG
import Proof.LocalCalderon.PropGerm
import Proof.LocalCalderon.CollarD1RaysFam
import Proof.LocalCalderon.Inhomogeneous
import Proof.LocalCalderon.GreenB0
import Proof.LocalCalderon.ENodeDefs
import Proof.LocalCalderon.ENodeGlue
import Proof.LocalCalderon.ENodeGlueRep
import Proof.LocalCalderon.ENodeGlueUnion
import Proof.LocalCalderon.CollarBGU
import Proof.LocalCalderon.LemCubic
import Proof.LocalCalderon.ENodeGlueAssembly
import Proof.LocalCalderon.ENodeGlueOneValue
import Proof.LocalCalderon.ENodeGlueUnionTube
import Proof.LocalCalderon.ENodeE3UCP
import Proof.LocalCalderon.CollarD4All
import Proof.LocalCalderon.CollarD4Jet
import Proof.LocalCalderon.CollarD4ShortDist
import Proof.LocalCalderon.CollarF2b
import Proof.LocalCalderon.ENodeC6Band
import Proof.LocalCalderon.CutReg
import Proof.LocalCalderon.GreenBdSmoothBounds
import Proof.LocalCalderon.CollarD1Assembly
import Proof.LocalCalderon.ENodeC8Cone
import Proof.LocalCalderon.GlobalAssembly
import Proof.LocalCalderon.CollarD4Expansions
import Proof.LocalCalderon.CollarD4Radial
import Proof.LocalCalderon.CollarD4J
import Proof.LocalCalderon.CollarD1Final
import Proof.LocalCalderon.ENodeE6II
import Proof.LocalCalderon.ENodeE6III
import Proof.LocalCalderon.CollarD4Frame
import Proof.LocalCalderon.GlobalG6Chart
import Proof.LocalCalderon.GlobalG2
import Proof.LocalCalderon.GlobalG10
import Proof.LocalCalderon.GlobalG10a
import Proof.LocalCalderon.GlobalN1Algebra
import Proof.LocalCalderon.GlobalN1Model
import Proof.LocalCalderon.GlobalN1C1Stmt
import Proof.LocalCalderon.GlobalT1Invisible
import Proof.LocalCalderon.GlobalT1Orth
import Proof.LocalCalderon.CollarD4IdxCore
import Proof.LocalCalderon.GlobalCap
import Proof.LocalCalderon.GlobalCapVolume
import Proof.LocalCalderon.ENodeE5Lin
import Proof.LocalCalderon.GlobalG6Main
import Proof.LocalCalderon.GlobalPatchBasic
import Proof.LocalCalderon.GlobalPatchReg
import Proof.LocalCalderon.GlobalPatchTopology
import Proof.LocalCalderon.GlobalPatchCapExt
import Proof.LocalCalderon.GlobalG9
import Proof.LocalCalderon.GlobalCapTensor
import Proof.LocalCalderon.CollarD4IdxLower
import Proof.LocalCalderon.GlobalN1BFlat
import Proof.LocalCalderon.GlobalN1BNormal
import Proof.LocalCalderon.CollarD4IdxCurv
import Proof.LocalCalderon.GlobalN1C1Flow
import Proof.LocalCalderon.GlobalN1C1
import Proof.LocalCalderon.GlobalG11Abstract
import Proof.LocalCalderon.GlobalG11Sol
import Proof.LocalCalderon.GlobalG8Interior
import Proof.LocalCalderon.ENodeE5Geom
import Proof.LocalCalderon.ENodeE5Holder
import Proof.LocalCalderon.ENodeE5Pt
import Proof.LocalCalderon.ENodeE5R1
import Proof.LocalCalderon.ENodeE5R1Pt
import Proof.LocalCalderon.ENodeE5Taylor
import Proof.LocalCalderon.ENodeC8MTAlg
import Proof.LocalCalderon.ENodeC8MTCalc
import Proof.LocalCalderon.ENodeC8MTCore
import Proof.LocalCalderon.ENodeC8MTPert
import Proof.LocalCalderon.GlobalT1DivChart
import Proof.LocalCalderon.GlobalT1DivGlue
import Proof.LocalCalderon.GlobalT1Div
import Proof.LocalCalderon.GlobalT1DivTools
import Proof.LocalCalderon.GlobalT1DivTrace
import Proof.LocalCalderon.GlobalT1DivXuH1
import Proof.LocalCalderon.GlobalT1DivXu
import Proof.LocalCalderon.GlobalT1DivXuTrace
import Proof.LocalCalderon.GlobalCapTensorL2
import Proof.LocalCalderon.GlobalCapTensorMain
import Proof.LocalCalderon.GlobalCapForm
import Proof.LocalCalderon.GlobalCapMetric
import Proof.LocalCalderon.ENodeLocalCases
import Proof.LocalCalderon.ENodeE2CodexComm
import Proof.LocalCalderon.ENodeE2CodexCompose
import Proof.LocalCalderon.ENodeE2CodexFinal
import Proof.LocalCalderon.ENodeE2CodexGerms
import Proof.LocalCalderon.ENodeE2CodexJoint
import Proof.LocalCalderon.ENodeE5
import Proof.LocalCalderon.ENodeE5CutJet
import Proof.LocalCalderon.ENodeE5Identity
import Proof.LocalCalderon.ENodeE5Jet
import Proof.LocalCalderon.ENodeE5PairData
import Proof.LocalCalderon.ENodeE5R1Identity
import Proof.LocalCalderon.ENodeE5R2Identity
import Proof.LocalCalderon.ENodeE5RemTest
import Proof.LocalCalderon.ENodeE5TailPt
import Proof.LocalCalderon.ENodeE5TestsData
import Proof.LocalCalderon.CollarD5Conformal
import Proof.LocalCalderon.CollarD5Phase
import Proof.LocalCalderon.CollarF1Absorb
import Proof.LocalCalderon.CollarF1Rellich
import Proof.LocalCalderon.CollarF1BoundaryFlux
import Proof.LocalCalderon.ENodeE2CodexLocal
import Proof.LocalCalderon.ENodeE2CodexPartition
import Proof.LocalCalderon.ENodeC8Dirichlet
import Proof.LocalCalderon.ENodeC8Cross
import Proof.LocalCalderon.ENodeC8CrossLevelPlan
import Proof.LocalCalderon.ENodeC8StrictParam
import Proof.LocalCalderon.ENodeE5Radial
import Proof.LocalCalderon.ENodeE5TailWeight
import Proof.LocalCalderon.ENodeE5TailInt
import Proof.LocalCalderon.CollarD4IdxAsm
import Proof.LocalCalderon.CollarD4IdxFam
import Proof.LocalCalderon.CollarD4IdxGeo
import Proof.LocalCalderon.CollarD4IdxInst
import Proof.LocalCalderon.CollarD4IdxPt
import Proof.LocalCalderon.CollarD4IdxShoot
import Proof.LocalCalderon.CollarD4Index
import Proof.LocalCalderon.ENodeE2CodexGeom
import Proof.LocalCalderon.ENodeE2CodexAction
import Proof.LocalCalderon.ENodeE2CodexWeights
import Proof.LocalCalderon.ENodeE2CodexInverse
import Proof.LocalCalderon.ENodeC8MTSwap
import Proof.LocalCalderon.ENodeC8Src
import Proof.LocalCalderon.ENodeC8SrcBand
import Proof.LocalCalderon.ENodeC8Level
import Proof.LocalCalderon.ENodeC8KnownSide
import Proof.LocalCalderon.ENodeC8LevelProp
import Proof.LocalCalderon.ENodeE5Coef
import Proof.LocalCalderon.ENodeE5Ops
import Proof.LocalCalderon.ENodeE5Meas
import Proof.LocalCalderon.ENodeE5R1Int
import Proof.LocalCalderon.ENodeE5R2Comm
import Proof.LocalCalderon.GlobalN1E1
import Proof.LocalCalderon.GlobalN0Gauge
import Proof.LocalCalderon.GlobalT1Final
import Proof.LocalCalderon.ENodeE7Final
import Proof.LocalCalderon.GlobalG7Main
import Proof.LocalCalderon.ENodeE1Final
import Proof.LocalCalderon.ENodeE2Rep
import Proof.LocalCalderon.GlobalPatchG3
import Proof.LocalCalderon.GlobalPatchG5
import Proof.LocalCalderon.GlobalT5
import Proof.LocalCalderon.GlobalT6
import Proof.LocalCalderon.ENodeE3MomentsI
import Proof.LocalCalderon.GreenBdBounds
import Proof.LocalCalderon.GreenBdDirichletBlock
import Proof.LocalCalderon.GreenBdInterior
import Proof.LocalCalderon.GreenBdLocalTranspose
import Proof.LocalCalderon.GreenBdSmoothRepresentative
import Proof.LocalCalderon.CollarD1CoreEx
import Proof.LocalCalderon.CollarD1FlowEikonalAlg
import Proof.LocalCalderon.ENodeE1Slices
import Proof.LocalCalderon.ENodeE1Product
import Proof.LocalCalderon.ENodeE1Reg
import Proof.LocalCalderon.ENodeE3Mass
import Proof.LocalCalderon.ENodeE3Support
import Proof.LocalCalderon.ENodeE3Approx
import Proof.LocalCalderon.CollarD4Elliptic
import Proof.LocalCalderon.Thm21CarlemanCore
import Proof.LocalCalderon.Thm21CarlemanWeight
import Proof.LocalCalderon.Thm21CarlemanSmooth
import Proof.LocalCalderon.Thm21CarlemanH2
import Proof.LocalCalderon.Thm21CarlemanComplex
import Proof.LocalCalderon.Thm21CarlemanGain
import Proof.LocalCalderon.GlobalNonlinearCaller
import Proof.LocalCalderon.GlobalN1MeasuredMomentCaller

-- Proof-only imports bring Mathlib C*-algebra instances that give ℂ a different
-- (definitionally equal) `NormedCommRing` path; erase that one locally so the
-- frozen statements elaborate exactly as in the reference.
attribute [-instance] instCommCStarAlgebraComplex

public section
namespace LocalCalderon
open Set MeasureTheory
open scoped ContDiff Manifold Topology ENNReal

variable {n : ℕ} [NeZero n]
  {M : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
  [ChartedSpace (EuclideanHalfSpace n) M] [IsManifold (𝓡∂ n) ∞ M]
  [MeasurableSpace M] [BorelSpace M]
  {N : Type*} [TopologicalSpace N] [T2Space N] [CompactSpace N] [ConnectedSpace N]
  [ChartedSpace (EuclideanHalfSpace n) N] [IsManifold (𝓡∂ n) ∞ N]
  [MeasurableSpace N] [BorelSpace N]


/-- Theorem 1.1, thm_main. One direction of inclusion already suffices. -/
theorem nonlinear (hn : 3 ≤ n)
    (g : Metric n M) (g' : Metric n N) (μ : Measure M) (ν : Measure N)
    (hμ : MetricVolume g μ) (hν : MetricVolume g' ν)
    (Γ : Set M) (Δ : Set N) (hΓ : Patch n Γ) (hΔ : Patch n Δ)
    (ι : M → N) (hι : PatchMap n Γ Δ ι)
    (A : Form n M) (A' : Form n N) (hA : SmoothForm A) (hA' : SmoothForm A')
    (q : M → ℂ) (q' : N → ℂ)
    (hq : ContMDiff (𝓡∂ n) 𝓘(ℝ, ℂ) ∞ q) (hq' : ContMDiff (𝓡∂ n) 𝓘(ℝ, ℂ) ∞ q') :
    DataInclusion g g' μ ν Γ Δ ι A A' q q' ↔ Gauges g g' Γ ι A A' q q' := by
  obtain ⟨m, hm⟩ : ∃ m : ℕ, n = m + 1 := ⟨n - 1, by omega⟩
  subst n
  exact Global.nonlinear_of_local_boundary
    (GlobalN1.subpatch_boundary_determination_of_normalized_jets
      (GlobalN1.normalized_jet_comparison_of_moment
        (GlobalN1.measured_collar_moment (m := m) (M := M) (N := N))))
    hn g g' μ ν hμ hν Γ Δ hΓ hΔ ι hι A A' hA hA' q q' hq hq'

/-- Theorem 1.3, thm_tensor. The vector field can move the unobserved boundary. -/
theorem metricKernel (hn : 3 ≤ n) (g : Metric n M) (μ : Measure M)
    (hμ : MetricVolume g μ) (Γ : Set M) (hΓ : Patch n Γ)
    (k : Tensor n M) (hk : SymmetricL2 k) :
    Invisible g μ Γ k ↔ WeakGauge g Γ k :=
  Global.metricKernel_of_harmonic_contact hn g μ hμ Γ hΓ k hk

/-- Theorem 1.5, thm_electric. Neither Dirichlet problem need be invertible. -/
theorem productDensity (hn : 2 ≤ n) (g : Metric n M) (μ : Measure M)
    (hμ : MetricVolume g μ) (Γ : Set M) (hΓ : Patch n Γ)
    (A₁ A₂ : Form n M) (h₁ : SmoothForm A₁) (h₂ : SmoothForm A₂)
    (q₁ q₂ : M → ℂ) (hq₁ : MemLp q₁ ⊤ μ) (hq₂ : MemLp q₂ ⊤ μ)
    (f : M → ℂ) (hf : MemLp f 2 μ)
    (h : ProductAnnihilator g μ Γ A₁ A₂ q₁ q₂ f) : f =ᵐ[μ] 0 := by
  exact Global.productDensity_of_weak_energy
    (Thm21.Geom.Energy.weak_product_energy_of_principal
      Thm21.Geom.Energy.principal_product_energy)
    (Global.ElectricCap.capPair n M)
    hn g μ hμ Γ hΓ A₁ A₂ h₁ h₂ q₁ q₂ hq₁ hq₂ f hf h

end LocalCalderon
