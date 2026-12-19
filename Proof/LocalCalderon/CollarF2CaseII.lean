module
public import Proof.LocalCalderon.CollarF2OrderedClosing
public import Proof.LocalCalderon.ENodeGlueAssembly
import TauCeti.MeasureTheory.Function.MemLpLoc
import Proof.LocalCalderon.CollarD5Spheres
import Proof.LocalCalderon.CollarF2b
import Proof.LocalCalderon.ENodeE1Final
import Proof.LocalCalderon.ENodeE2CodexFinal
import Proof.LocalCalderon.ENodeE3Moments
import Proof.LocalCalderon.ENodeE5
import Proof.LocalCalderon.ENodeE6II
import Proof.LocalCalderon.ENodeGlueUnionTube
import Proof.LocalCalderon.ENodeGlueOneValue
import Mathlib

public section
namespace LocalCalderon.Thm21.Geom
open Set MeasureTheory Filter TopologicalSpace LocalCalderon.Thm21 LocalCalderon.Thm21.Geom.Trace
open scoped ContDiff Topology ENNReal
variable {n : ℕ}
set_option linter.unusedVariables false

/-- The Case II tube witnesses include weak equations for the same jets as the trace estimate. -/
@[expose] def CaseIIJetPayload (S : Setting n) (m : ℕ) (Kc CF : ℝ) (J : E n → ℂ) : Prop :=
  ∀ (N : Set (P n)) (H' : P n → ℂ), S.UnionExt m N H' →
    ∃ (L₁n L₂n : Op n) (F₀ : P n → ℂ) (DH : P n → P n →L[ℝ] ℂ)
      (D2H : P n → P n →L[ℝ] P n →L[ℝ] ℂ) (Cprep : ℝ),
      S.C.NormOp 0 Kc L₁n ∧ S.C.NormOp 1 Kc L₂n ∧
        ∀ s ∈ Ioc (0 : ℝ) 1,
          S.C.TraceRest m s n CF Cprep L₁n L₂n H' F₀ DH D2H J ∧
            TraceKernelJets S.C m s L₁n L₂n H' F₀ DH D2H

/-- The root-chart preparation with genuine weak jets and Green constants chosen after the collar power. -/
@[expose] def SetupIIWeakStmt (n : ℕ) : Prop :=
  ∀ (hn : 3 ≤ n) (I : Interface n)
      (g : E n → Matrix (Fin n) (Fin n) ℝ) (hg : SmoothElliptic I.U g)
      (hharm : ∀ k, ∀ x ∈ I.U, ∑ i, d1 (fun z => Dg g z i k) i x = 0)
      (C : E n → Matrix (Fin n) (Fin n) ℂ)
      (hCs : ∀ᵐ x ∂(volume.restrict (I.U : Set (E n))), (C x).transpose = C x)
      (hC2 : ∀ i k, L2Loc (I.U : Set (E n)) (fun x => C x i k))
      (hCW : ∀ i k, (fun x => C x i k) =ᵐ[volume.restrict I.W] 0)
      (hdiv : ∀ k, ∀ φ : E n → ℂ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ I.U →
        ∑ i, ∫ x, C x i k * d1 φ i x = 0)
      (G H : P n → ℂ) (hG : GreenKernel (divOp g) I.U G)
      (hH : WeakMixed (divOp g) (divOp g) (fun φ y => -(∑ i, ∑ k, C y i k * d2 φ i k y)) I.X G H)
      (hvan : I.Vanishes H),
    ∃ (K : ℕ → ℝ) (Kc Cf CJ : ℝ), ∀ m : ℕ, ∃ (CG CF : ℝ) (S : Setting n)
      (Cd : E n → Matrix (Fin n) (Fin n) ℂ), CaseIIOut S m K Kc CG CF Cf CJ Cd ∧ CaseIIJetPayload S m Kc CF (Jsum Cd) ∧
      ((∃ V ∈ 𝓝 (0 : E n), ∀ i k, (fun x => Cd x i k) =ᵐ[volume.restrict V] 0) →
        ∃ V ∈ 𝓝 (0 : E n), ∀ i k, (fun x => C x i k) =ᵐ[volume.restrict V] 0)

theorem thm21II_of_weak_nodes (hSetup : SetupIIWeakStmt n) (hD5 : PropSpheresStmt n)
    (hUT : UnionTubeStmt n) (hE1 : ErrorsStmt n) (hE2 : InnerStmt n) (hOV : OneValueRepStmt n)
    (hF2b : IntermediateBoundStmt n) (hM : MomentsIIStmt n) (hF2 : PropTraceFixedWeakStmt n)
    (hE5 : TestsStmt n) (hE6 : LinIIStmt n) : Thm21II n := by
  intro hn I g hg hharm C hCs hC2 hCW hdiv G H hG hH hvan
  have hn2 : 2 ≤ n := by omega
  obtain ⟨K, Kc, Cf, CJ, hS⟩ := hSetup hn I g hg hharm C hCs hC2 hCW hdiv G H hG hH hvan
  obtain ⟨θ₀, hθ⟩ := exists_isStep
  obtain ⟨Cc, mc, hch0⟩ := chain_s hE1 hE2 hOV hF2b hn2 K Kc θ₀ hθ
  obtain ⟨m₅, h5⟩ := hD5 hn2 K 0
  obtain ⟨m₆, h6⟩ := hF2 hn2 K Kc n 0 (Or.inl ⟨rfl, rfl⟩)
  obtain ⟨m₇, h7⟩ := hE5 hn2 K Kc θ₀ hθ 1 le_rfl 0 (n + 1)
  obtain ⟨m₈, h8⟩ := hE6 hn K Kc
  obtain ⟨m₉, h9⟩ := hM hn2 K Kc θ₀ hθ
  obtain ⟨m, hm⟩ : ∃ m, m = 2 * (mc + m₅ + m₆ + m₇ + m₈ + m₉) := ⟨_, rfl⟩
  have hev : Even m := hm ▸ even_two_mul _
  obtain ⟨CG, CF, S, Cd, hO, hJets, hback⟩ := hS m
  obtain ⟨CH, hch⟩ := hch0 CG 1 one_pos
  -- D5 at every `s`, then (uniontube)
  have hsph : ∀ s ∈ Ioc (0 : ℝ) 1, S.ExtendsTo (S.spheres m s) := fun s hs =>
    h5 m (by omega) hev s hs S hO.std.bounded (S.C.metricBound_of_eq hO.geq m s) hO.cone
  obtain ⟨N, H', hU⟩ := hUT hn2 S m hO.std.cstd.Yconn hsph
  obtain ⟨L₁n, L₂n, F₀, DH, D2H, Cprep, hN₁, hN₂, hrest⟩ := hJets N H' hU
  -- every `s`: errors, inner representation, (c) with `a = R₁ᵀ1 = 0`, affine moments
  have hper : ∀ s ∈ Ioc (0 : ℝ) 1, ∃ R₁ R₂c : P n → ℂ, S.Errors θ₀ m s Cc H' R₁ R₂c ∧
      S.Inner θ₀ m s H' R₁ R₂c ∧ S.C.TraceC m s CH H' 0 ∧
      (∀ k, mom1 R₁ (affFam k) =ᵐ[volume.restrict (interior S.C.Y)] 0) ∧
      (∀ k, S.mom2 θ₀ m s R₂c (affFam k) =ᵐ[volume.restrict S.C.Y₀] 0) := by
    intro s hs
    obtain ⟨R₁, R₂c, hR, hI, hc⟩ := hch m (by omega) s hs S hO.std hO.green _ S.C.vBd_one N H'
      (S.extAt_of_unionExt hU hs)
    obtain ⟨hm1, hm2⟩ := h9 m (by omega) s hs S hO.std hO.aff N H' Cc R₁ R₂c
      (S.extAt_of_unionExt hU hs) hR hI
    refine ⟨R₁, R₂c, hR, hI, S.C.traceC_congr_a hc ?_ hO.std.cstd.Yfront, hm1, hm2⟩
    filter_upwards [hm1 0] with y hy
    simpa [affFam] using hy
  -- F2, fixed dilation
  obtain ⟨Cm, hCm⟩ := h6 m (by omega) hev CF CH S.C hO.std.bounded hO.geq L₁n L₂n hN₁ hN₂ S.C.Y
    (S.C.χ_supp.trans interior_subset) subset_rfl S.C.Y_compact.measurableSet
    H' F₀ DH D2H (Jsum Cd) 0 (show AEMeasurable (fun _ => (0 : ℂ)) _ from aemeasurable_const)
    ⟨Cprep, fun s hs => by
      obtain ⟨R₁, R₂c, -, -, hc, -, -⟩ := hper s hs
      exact ⟨S.C.traceHyp_of_rest (hrest s hs).1 hc, (hrest s hs).2⟩⟩
  -- E5 at every `s`
  obtain ⟨Cm', hCm'⟩ := h7 m (by omega) CJ Cf CG Cc Cm
  have hTB : ∀ s ∈ Ioc (0 : ℝ) 1, S.TestBound 0 0 m s 1 0 S.C.Y (Jsum Cd) 0 Cm' := by
    intro s hs
    obtain ⟨R₁, R₂c, hR, hI, -, hm1, hm2⟩ := hper s hs
    exact hCm' s hs S hO.std hO.cb2 hO.green 0 0 (locOp_zero 1) (locOp_zero 1) affFam affFam hO.jet
      hO.jet (Or.inl ⟨fun k => affFam_contDiffOn k, rfl, le_rfl⟩) S.C.Y (Jsum Cd) 0 (S.C.χ_supp.trans interior_subset) subset_rfl hO.bsize N H' R₁ R₂c
      (S.extAt_of_unionExt hU hs) hR hI
      (fun k => (hm1 k).mono fun y hy => by simpa using hy)
      (fun k => (hm2 k).mono fun y hy => by simpa using hy)
      (hCm s hs)
  -- E6
  exact hback (h8 m (by omega) Cm' S hO.std Cd hO.bdef hO.l2 hO.zeroW hO.symm hTB)

/-- Case II from the normalized collar preparation and the weak product energy estimate. -/
theorem local_caseII_of_weak_preparation (hSetup : SetupIIWeakStmt n)
    (hEnergy : WeakProductEnergy n) : Thm21II n :=
  thm21II_of_weak_nodes hSetup prop_spheres union_tube e12_errors E2Codex.lemma_inner
    one_value_rep intermediate_bound moments_ii (prop_trace_fixed_of_weak_energy hEnergy)
    (E5.lemma_tests n) linearized_ii

end LocalCalderon.Thm21.Geom
