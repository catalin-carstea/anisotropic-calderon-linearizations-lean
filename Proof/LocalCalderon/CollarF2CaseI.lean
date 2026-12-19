module
public import Proof.LocalCalderon.CollarF2OrderedClosing
public import Proof.LocalCalderon.ENodeGlueAssembly
public import Proof.LocalCalderon.ENodeSetupIIIChartMixed
public import Proof.LocalCalderon.ENodeSetupIIIChart
import TauCeti.MeasureTheory.Function.MemLpLoc
import Proof.LocalCalderon.CollarD5Spheres
import Proof.LocalCalderon.CollarF2b
import Proof.LocalCalderon.ENodeE1Final
import Proof.LocalCalderon.ENodeE2CodexFinal
import Proof.LocalCalderon.ENodeE3Moments
import Proof.LocalCalderon.ENodeE5
import Proof.LocalCalderon.ENodeE7Final
import Proof.LocalCalderon.ENodeE3MomentsI
import Proof.LocalCalderon.ENodeGlueUnionTube
import Proof.LocalCalderon.ENodeGlueOneValue
import Mathlib

public section
namespace LocalCalderon.Thm21.Geom
open Set MeasureTheory Filter TopologicalSpace LocalCalderon.Thm21 Trace
open scoped ContDiff Topology ENNReal
variable {n : ℕ}
set_option linter.unusedVariables false

/-- Weak equations for the same jets that enter the uniform trace estimate. -/
@[expose] def CaseIJetPayload (F : CaseI n) (m : ℕ) (Kc CF Cprep : ℝ) : Prop :=
  ∀ s ∈ Ioc (0 : ℝ) 1, ∀ (N : Set (P n)) (H' : P n → ℂ), F.S.ExtAt m s N H' →
    ∃ (L₁n L₂n : Op n) (F₀ : P n → ℂ) (DH : P n → P n →L[ℝ] ℂ)
      (D2H : P n → P n →L[ℝ] P n →L[ℝ] ℂ),
      F.S.C.NormOp 0 Kc L₁n ∧ F.S.C.NormOp 1 Kc L₂n ∧
        F.S.C.TraceRest m s n CF Cprep L₁n L₂n H' F₀ DH D2H F.Jc ∧
        TraceKernelJets F.S.C m s L₁n L₂n H' F₀ DH D2H

/-- Case I preparation with weak equations at each member of the dilation sequence. -/
@[expose] def SetupIWeakStmt (n : ℕ) : Prop :=
  ∀ (hn : 3 ≤ n) (I : Interface n)
      (g : Fin 2 → E n → Matrix (Fin n) (Fin n) ℝ) (hg : ∀ j, SmoothElliptic I.U (g j))
      (om : Fin 2 → E n → ℂ) (hω : ∀ j, ContDiffOn ℝ ∞ (om j) I.U)
      (hom1 : ∀ j, ∀ x ∈ I.U, ‖om j x‖ = 1) (hom0 : ∀ j, om j 0 = 1)
      (b : Fin 2 → E n → Fin n → ℂ) (hb : ∀ j i, ContDiffOn ℝ ∞ (fun x => b j x i) I.U)
      (hdivb : ∀ j, ∀ x ∈ I.U, ∑ i, d1 (fun z => b j z i) i x = 0)
      (hW : ∀ x ∈ I.W, Dbal (om 0) (g 0) x = Dbal (om 1) (g 1) x ∧ b 0 x = b 1 x)
      (Uf Vf : Fin 2 → Fin n → E n → ℂ)
      (hUs : ∀ j l, ContDiffOn ℝ ∞ (Uf j l) I.U) (hVs : ∀ j l, ContDiffOn ℝ ∞ (Vf j l) I.U)
      (hUeq : ∀ j l, ∀ x ∈ I.U, (balancedOp (Dbal (om j) (g j)) (b j)).app (Uf j l) x = 0)
      (hVeq : ∀ j l, ∀ x ∈ I.U, (balancedOp (Dbal (om j) (g j)) (b j)).appT (Vf j l) x = 0)
      (hUW : ∀ l, ∀ x ∈ I.W, Uf 0 l x = Uf 1 l x) (hVW : ∀ l, ∀ x ∈ I.W, Vf 0 l x = Vf 1 l x)
      (hRe : ∀ j l, ∀ x ∈ I.U, (Uf j l x).re = x l)
      (hU0 : ∀ j l, Uf j l 0 = 0 ∧ ∀ k, d1 (Uf j l) k 0 = if l = k then 1 else 0)
      (hV0 : ∀ j l, Vf j l 0 = 0 ∧ ∀ k, d1 (Vf j l) k 0 = if l = k then 1 else 0)
      (G H : P n → ℂ) (hG : GreenKernel (balancedOp (Dbal (om 0) (g 0)) (b 0)) I.U G)
      (hH : WeakMixed (balancedOp (Dbal (om 0) (g 0)) (b 0)) (balancedOp (Dbal (om 1) (g 1)) (b 1))
        (fun φ => (balancedOp (Dbal (om 1) (g 1)) (b 1)).app φ -
          (balancedOp (Dbal (om 0) (g 0)) (b 0)).app φ) I.X G H)
      (hvan : I.Vanishes H)
      (hbound : ∃ C : ℝ, ∃ V ∈ 𝓝 (0 : E n),
        ∀ᵐ p ∂(volume.restrict (I.X ∩ V ×ˢ V)), ‖H p‖ ≤ C * ‖p.1 - p.2‖ ^ ((2 : ℝ) - n)),
    ∃ (e : E n ≃L[ℝ] E n) (K : ℕ → ℝ) (Kc CG CF CJ Cf C₀ : ℝ),
      ∀ m : ℕ, 0 < m → ∃ (Fs : ℕ → CaseI n) (Cprep : ℝ),
      (∀ j, CaseIOut (Fs j) m K Kc CG CF CJ Cf C₀ Cprep) ∧
      (∀ j, (Fs j).S.DilOf (Interface.linearPull I e) (G ∘ pairChart e) (H ∘ pairChart e)) ∧
      (∀ j, CaseIJetPayload (Fs j) m Kc CF Cprep) ∧ CaseI.Conv Fs ∧
      ((∃ j, ∀ y ∈ (Fs j).S.C.Y, (Fs j).Jr y ≤ rS m 0 ((Fs j).S.C.t y) ^ (((n : ℝ) + 1) / 2)) →
        ∃ V ∈ 𝓝 (0 : E n), ∀ x ∈ V, Dbal (om 0) (g 0) x = Dbal (om 1) (g 1) x ∧ b 0 x = b 1 x)

theorem thm21I_of_weak_nodes (hSetup : SetupIWeakStmt n) (hD5 : PropSpheresStmt n)
    (hE1 : ErrorsStmt n) (hE2 : InnerStmt n) (hOV : OneValueRepStmt n)
    (hF2b : IntermediateBoundStmt n) (hM : MomentsIStmt n) (hF2 : PropTraceUniformWeakStmt n)
    (hE5 : TestsStmt n) (hE7 : ContactStmt n) : Thm21I n := by
  intro hn I g hg om hω hom1 hom0 b hb hdivb hW Uf Vf hUs hVs hUeq hVeq hUW hVW hRe hU0 hV0
    G H hG hH hvan hbound
  have hn2 : 2 ≤ n := by omega
  obtain ⟨e, K, Kc, CG, CF, CJ, Cf, C₀, hS⟩ := hSetup hn I g hg om hω hom1 hom0 b hb hdivb hW Uf Vf
    hUs hVs hUeq hVeq hUW hVW hRe hU0 hV0 G H hG hH hvan hbound
  obtain ⟨θ₀, hθ⟩ := exists_isStep
  obtain ⟨Cc, mc, hch0⟩ := chain_s hE1 hE2 hOV hF2b hn2 K Kc θ₀ hθ
  obtain ⟨CH, hch⟩ := hch0 CG 1 one_pos
  obtain ⟨m₅, h5⟩ := hD5 hn2 K C₀
  obtain ⟨m₆, h6⟩ := hF2 hn2 K Kc C₀ CF CH n 0 (Or.inl ⟨rfl, rfl⟩)
  obtain ⟨m₇, h7⟩ := hE5 hn2 K Kc θ₀ hθ 1 le_rfl 0 (n + 1)
  obtain ⟨m₈, h8⟩ := hM hn2 K Kc θ₀ hθ
  obtain ⟨m₉, h9⟩ := hE7 hn K Kc
  obtain ⟨m, hm⟩ : ∃ m, m = 2 * (1 + mc + m₅ + m₆ + m₇ + m₈ + m₉) := ⟨_, rfl⟩
  have hev : Even m := hm ▸ even_two_mul _
  obtain ⟨Fs, Cprep, hO, -, hJets, hconv, hback⟩ := hS m (by omega)
  obtain ⟨Cm, hCm⟩ := h6 m (by omega) hev Cprep
  obtain ⟨Cm', hCm'⟩ := h7 m (by omega) CJ Cf CG Cc Cm
  have hp : (0 : ℝ) ≤ ((n : ℝ) + 1) / 2 := by positivity
  -- (scalechoice) at every dilation of the sequence
  have hsc := fun j => scale_choice m _ hp _ (Fs j).S.C.Y_compact _ (Fs j).S.C.t_continuousOn
    _ (hO j).Jcont (hO j).Jone
  choose sq hsq0 hsq using hsc
  by_cases h0 : ∃ j, sq j = 0
  · obtain ⟨j, hj⟩ := h0
    exact hback ⟨j, by rw [← hj]; exact (hsq j).1⟩
  · simp only [not_exists] at h0
    exfalso
    have hs : ∀ j, sq j ∈ Ioc (0 : ℝ) 1 :=
      fun j => ⟨lt_of_le_of_ne (hsq0 j).1 (Ne.symm (h0 j)), (hsq0 j).2⟩
    refine h9 m (by omega) hev Cm' Fs sq (fun j => (hO j).std) hconv
      (fun j => ⟨(hs j).1, (hs j).2, (hsq j).1, (hsq j).2⟩) (fun j => ?_)
    have hMB := (hO j).mb (sq j) (hs j) (hsq j).1
    obtain ⟨N, H', hext⟩ := (Fs j).S.extAt_of_extendsTo
      (h5 m (by omega) hev (sq j) (hs j) (Fs j).S (hO j).std.bounded hMB (hO j).cone)
    obtain ⟨R₁, R₂c, hR, hI, hc⟩ := hch m (by omega) (sq j) (hs j) (Fs j).S (hO j).std
      (hO j).green _ (Fs j).S.C.vBd_one N H' hext
    obtain ⟨hm0, hmV, hmU⟩ := h8 m (by omega) (sq j) (hs j) (Fs j) (hO j).std N H' Cc R₁ R₂c
      hext hR hI
    obtain ⟨L₁n, L₂n, F₀, DH, D2H, hN₁, hN₂, hrest, hjets⟩ := (hJets j) (sq j) (hs j) N H' hext
    have hc0 : (Fs j).S.C.TraceC m (sq j) CH H' 0 := (Fs j).S.C.traceC_congr_a hc
      (hm0.mono fun y hy => by simpa using hy) (hO j).std.cstd.Yfront
    have htr := hCm (sq j) (hs j) (Fs j).S.C (hO j).std.bounded hMB L₁n L₂n hN₁ hN₂ (Fs j).S.C.Y
      ((Fs j).S.C.χ_supp.trans interior_subset) subset_rfl (Fs j).S.C.Y_compact.measurableSet H' F₀ DH D2H (Fs j).Jc 0
      (show AEMeasurable (fun _ => (0 : ℂ)) _ from aemeasurable_const)
      ((Fs j).S.C.traceHyp_of_rest hrest hc0) hjets
    exact hCm' (sq j) (hs j) (Fs j).S (hO j).std (hO j).cb2 (hO j).green (Fs j).T (Fs j).Sop
      (Fs j).locOp_T (Fs j).locOp_Sop (Fs j).Vfam (Fs j).Ufam (hO j).jetV (hO j).jetU
      (Or.inl ⟨fun k => (Fs j).Ufam_contDiffOn k, rfl, le_rfl⟩)
      (Fs j).S.C.Y (Fs j).Jc 0 ((Fs j).S.C.χ_supp.trans interior_subset) subset_rfl (hO j).bsize
      N H' R₁ R₂c hext hR hI hmV hmU htr

/-- Case I from the uniform normalized preparation and the weak energy estimate. -/
theorem local_caseI_of_weak_preparation (hSetup : SetupIWeakStmt n)
    (hEnergy : WeakProductEnergy n) : Thm21I n :=
  thm21I_of_weak_nodes hSetup prop_spheres e12_errors E2Codex.lemma_inner one_value_rep
    intermediate_bound moments_i (prop_trace_uniform_of_weak_energy hEnergy) (E5.lemma_tests n) E7.contact

#print axioms local_caseI_of_weak_preparation
end LocalCalderon.Thm21.Geom
