module
public import Proof.LocalCalderon.ENodeSetupIIIRoot
public import Proof.LocalCalderon.ENodeGlueAssembly
import TauCeti.MeasureTheory.Function.MemLpLoc
import Proof.LocalCalderon.CollarD5Spheres
import Proof.LocalCalderon.CollarF2b
import Proof.LocalCalderon.ENodeE1Final
import Proof.LocalCalderon.ENodeE2CodexFinal
import Proof.LocalCalderon.ENodeE3Moments
import Proof.LocalCalderon.ENodeE5
import Proof.LocalCalderon.ENodeE6III
import Proof.LocalCalderon.ENodeGlueUnionTube
import Proof.LocalCalderon.ENodeGlueOneValue
import Mathlib

public section
namespace LocalCalderon.Thm21.Geom
open Set MeasureTheory Filter TopologicalSpace LocalCalderon.Thm21 LocalCalderon.Thm21.Geom.Trace
open scoped ContDiff Topology ENNReal
variable {n : ℕ}
set_option linter.unusedVariables false

private theorem caseIII_moment_aemeasurable {S : Setting n} {θ₀ : ℝ → ℝ} {m : ℕ}
    {s Cc : ℝ} {H' R₁ R₂c : P n → ℂ} {v u : E n → ℂ}
    (hR : S.Errors θ₀ m s Cc H' R₁ R₂c) (hM : S.MassId θ₀ m s R₁ R₂c v u)
    (hv : ContDiffOn ℝ 1 v S.C.Ω) :
    AEMeasurable (fun y => mom1 R₁ v y / v y) (volume.restrict S.C.Y) := by
  let U := interior S.C.Y
  let a := fun y => mom1 R₁ v y / v y
  have hU : IsOpen U := isOpen_interior
  have hUΩ : U ⊆ S.C.Ω := fun _ hy => S.C.Y_sub_Ω (interior_subset hy)
  have hml : TauCeti.MemLpLoc 2 U (mom1 R₁ v) volume :=
    TauCeti.memLpLoc_iff.2 hM.1
  have hm := (hml.aestronglyMeasurable_restrict hU.isLocallyClosed).aemeasurable
  have hvm := (hv.continuousOn.mono hUΩ).aemeasurable (μ := volume) hU.measurableSet
  have hma : AEMeasurable a (volume.restrict U) := hm.div hvm
  have heq : U.indicator a = a := by
    funext y
    by_cases hy : y ∈ U
    · exact indicator_of_mem hy a
    · rw [indicator_of_notMem hy]
      have hr (x : E n) : R₁ (x, y) = 0 := by
        by_contra h
        exact hy (hR.1 (x, y) h).1
      simp [a, mom1, hr]
  have ha := (aemeasurable_indicator_iff hU.measurableSet).2 hma
  rw [heq] at ha
  exact ha.mono_ac Measure.restrict_le_self.absolutelyContinuous


/-! The per-source assembly follows the checked proof in CollarF2CaseIII.
Its preparation input carries the actual implication back to the original
source germ, so a collar may be prepared after a linear change of chart. -/

/-- Case III assembly for one prepared source with the root-coordinate
vanishing implication retained through all changes of chart. -/
theorem caseIII_zero_of_preparation (hn : 2 ≤ n) {f : E n → ℂ}
    (hD5 : PropSpheresStmt n) (hUT : UnionTubeStmt n) (hE1 : ErrorsStmt n)
    (hE2 : InnerStmt n) (hOV : OneValueRepStmt n) (hF2b : IntermediateBoundStmt n)
    (hMa : MassStmt n) (hM : MomentsIIIStmt n) (hEnergy : WeakProductEnergy n)
    (hE5 : TestsStmt n) (hE6 : LinIIIStmt n)
    (hSetup : ∃ (K : ℕ → ℝ) (Kc Cf CJ Cv : ℝ), 0 < Cv ∧ ∀ m : ℕ, ∃ (CG CF : ℝ) (S : Setting n)
      (gd : MetricField n) (A₀ A₁ : E n → Fin n → ℂ) (q₀ q₁ fd vd ud : E n → ℂ),
      CaseIIIOut S m K Kc CG CF Cf CJ Cv gd A₀ A₁ q₀ q₁ fd vd ud ∧
      CaseIIIJetPayload S m Kc CF fd ∧
      ((∃ V ∈ 𝓝 (0 : E n), fd =ᵐ[volume.restrict V] 0) →
        ∃ V ∈ 𝓝 (0 : E n), f =ᵐ[volume.restrict V] 0)) :
    ∃ V ∈ 𝓝 (0 : E n), f =ᵐ[volume.restrict V] 0 := by
  obtain ⟨K, Kc, Cf, CJ, Cv, hCv, hS⟩ := hSetup
  obtain ⟨θ₀, hθ⟩ := exists_isStep
  obtain ⟨Cc, mc, hch0⟩ := chain_s hE1 hE2 hOV hF2b hn K Kc θ₀ hθ
  obtain ⟨m₅, h5⟩ := hD5 hn K 0
  obtain ⟨m₆, h6⟩ := prop_trace_fixed_of_weak_energy hEnergy hn K Kc (n - 2 * alphaN n) (1 / 4) (Or.inr ⟨rfl, rfl⟩)
  obtain ⟨m₇, h7⟩ := hE5 hn K Kc θ₀ hθ 0 zero_le_one (1 / 4) 1
  obtain ⟨m₈, h8⟩ := hE6 hn K Kc
  obtain ⟨m₉, h9⟩ := hM hn K Kc θ₀ hθ
  obtain ⟨m₁₀, h10⟩ := hMa hn K Kc θ₀ hθ
  obtain ⟨m, hm⟩ : ∃ m, m = 2 * (mc + m₅ + m₆ + m₇ + m₈ + m₉ + m₁₀) := ⟨_, rfl⟩
  have hev : Even m := hm ▸ even_two_mul _
  -- the dilation, hence `CG`, `CF`, is chosen after `m`
  obtain ⟨CG, CF, S, gd, A₀, A₁, q₀, q₁, fd, v, u, hO, hJets, hback⟩ := hS m
  obtain ⟨CH, hch⟩ := hch0 CG Cv hCv
  have hv0 : ∀ y ∈ S.C.Ω, v y ≠ 0 := fun y hy h => by
    have := (hO.vbd.2 y hy).1
    rw [h, norm_zero] at this
    exact absurd this (not_le.2 (inv_pos.2 hCv))
  have hu0 : ∀ y ∈ S.C.Ω, u y ≠ 0 := fun y hy h => by
    have := (hO.ubd.2 y hy).1
    rw [h, norm_zero] at this
    exact absurd this (not_le.2 (inv_pos.2 hCv))
  have hB0 : ∃ c0 : E n → ℂ, ∀ φ y, S.B φ y = c0 y * φ y :=
    ⟨fun y => (Jg gd y : ℂ) * fd y, hO.bdef⟩
  -- D5 at every `s`, then (uniontube)
  have hsph : ∀ s ∈ Ioc (0 : ℝ) 1, S.ExtendsTo (S.spheres m s) := fun s hs =>
    h5 m (by omega) hev s hs S hO.std.bounded (S.C.metricBound_of_eq hO.geq m s) hO.cone
  obtain ⟨N, H', hU⟩ := hUT hn S m hO.std.cstd.Yconn hsph
  obtain ⟨L₁n, L₂n, F₀, DH, D2H, Cprep, hN₁, hN₂, hrest⟩ := hJets N H' hU
  have hper : ∀ s ∈ Ioc (0 : ℝ) 1, ∃ R₁ R₂c : P n → ℂ, S.Errors θ₀ m s Cc H' R₁ R₂c ∧
      S.Inner θ₀ m s H' R₁ R₂c ∧ S.C.TraceC m s CH H' (fun y => mom1 R₁ v y / v y) :=
    fun s hs => hch m (by omega) s hs S hO.std hO.green v hO.vbd N H' (S.extAt_of_unionExt hU hs)
  -- `s = 1` fixes `a = R₁ᵀv/v` and `b = R₂u/u`
  have h1 : (1 : ℝ) ∈ Ioc (0 : ℝ) 1 := ⟨one_pos, le_rfl⟩
  obtain ⟨R₁o, R₂co, hRo, hIo, -⟩ := hper 1 h1
  obtain ⟨a₀, ha₀⟩ : ∃ a₀ : E n → ℂ, a₀ = fun y => mom1 R₁o v y / v y := ⟨_, rfl⟩
  obtain ⟨b₀, hb₀⟩ : ∃ b₀ : E n → ℂ, b₀ = fun x => S.mom2 θ₀ m 1 R₂co u x / u x := ⟨_, rfl⟩
  have hsame : ∀ s ∈ Ioc (0 : ℝ) 1, ∀ R₁ R₂c : P n → ℂ, S.Errors θ₀ m s Cc H' R₁ R₂c →
      S.Inner θ₀ m s H' R₁ R₂c →
      mom1 R₁ v =ᵐ[volume.restrict (interior S.C.Y)] mom1 R₁o v ∧
        S.mom2 θ₀ m s R₂c u =ᵐ[volume.restrict S.C.Y₀] S.mom2 θ₀ m 1 R₂co u :=
    fun s hs R₁ R₂c hR hI => h9 m (by omega) S hO.std v u hO.vbd.1 hO.ubd.1 hO.solv hO.solu hB0
      s hs 1 h1 N N H' H' Cc Cc R₁ R₂c R₁o R₂co (S.extAt_of_unionExt hU hs) hR hI
      (S.extAt_of_unionExt hU h1) hRo hIo
  -- E3a at `s = 1` gives the moment identities used by E6
  have hMass := h10 m (by omega) 1 h1 S hO.std N H' Cc R₁o R₂co (S.extAt_of_unionExt hU h1) hRo
    hIo v u hO.vbd.1 hO.ubd.1 hO.solv hO.solu (Or.inr hB0)
  have ha₀m : AEMeasurable a₀ (volume.restrict S.C.Y) := by
    rw [ha₀]
    exact caseIII_moment_aemeasurable hRo hMass hO.vbd.1
  -- F2, fixed dilation, with `a = a₀`
  obtain ⟨Cm, hCm⟩ := h6 m (by omega) hev CF CH S.C hO.std.bounded hO.geq L₁n L₂n hN₁ hN₂
    (tsupport S.C.χ) subset_rfl (S.C.χ_supp.trans interior_subset) (isClosed_tsupport _).measurableSet
    H' F₀ DH D2H fd a₀ ha₀m
    ⟨Cprep, fun s hs => by
      obtain ⟨R₁, R₂c, hR, hI, hc⟩ := hper s hs
      refine ⟨S.C.traceHyp_of_rest (hrest s hs).1
        (S.C.traceC_congr_a hc ?_ hO.std.cstd.Yfront), (hrest s hs).2⟩
      filter_upwards [(hsame s hs R₁ R₂c hR hI).1] with y hy
      rw [ha₀]
      simp only [hy]⟩
  -- E5 at every `s`, with `T = b₀·`, `S = -a₀·`
  obtain ⟨Cm', hCm'⟩ := h7 m (by omega) CJ Cf CG Cc Cm
  have hTB : ∀ s ∈ Ioc (0 : ℝ) 1, S.TestBound (fun F x => b₀ x * F x)
      (fun F x => -(a₀ x * F x)) m s 0 (1 / 4) (tsupport S.C.χ) fd a₀ Cm' := by
    intro s hs
    obtain ⟨R₁, R₂c, hR, hI, -⟩ := hper s hs
    obtain ⟨hs1, hs2⟩ := hsame s hs R₁ R₂c hR hI
    refine hCm' s hs S hO.std hO.cb2 hO.green _ _ (locOp_mul b₀) (locOp_negMul a₀) (fun _ => v)
      (fun _ => u) hO.jetv hO.jetu
      (Or.inr ⟨⟨fun y => (Jg gd y : ℂ) * fd y, fun φ y => hO.bdef φ y⟩, by norm_num⟩) (tsupport S.C.χ) fd a₀ subset_rfl
      (S.C.χ_supp.trans interior_subset) hO.bsize N H' R₁ R₂c (S.extAt_of_unionExt hU hs) hR hI
      (fun _ => ?_) (fun _ => ?_) (hCm s hs)
    · filter_upwards [ae_restrict_mem isOpen_interior.measurableSet, hs1] with y hy hyeq
      have hvy := hv0 y (S.C.Y_sub_Ω (interior_subset hy))
      rw [ha₀]
      simp only [Pi.zero_apply, hyeq, div_mul_cancel₀ _ hvy, add_neg_cancel]
    · filter_upwards [ae_restrict_mem S.C.Y₀_open.measurableSet, hs2] with x hx hxeq
      have hux := hu0 x (S.C.Y_sub_Ω (interior_subset (S.C.Y₀_sub_int hx)))
      rw [hb₀]
      simp only [Pi.zero_apply, hxeq, div_mul_cancel₀ _ hux, sub_self]
  have hav : (fun y => a₀ y * v y) =ᵐ[volume.restrict (interior S.C.Y)] mom1 R₁o v := by
    filter_upwards [ae_restrict_mem isOpen_interior.measurableSet] with y hy
    rw [ha₀]
    exact div_mul_cancel₀ _ (hv0 y (S.C.Y_sub_Ω (interior_subset hy)))
  have hbu : (fun x => b₀ x * u x) =ᵐ[volume.restrict S.C.Y₀] S.mom2 θ₀ m 1 R₂co u := by
    filter_upwards [ae_restrict_mem S.C.Y₀_open.measurableSet] with x hx
    rw [hb₀]
    exact div_mul_cancel₀ _ (hu0 x (S.C.Y_sub_Ω (interior_subset (S.C.Y₀_sub_int hx))))
  -- E6
  exact hback (h8 m (by omega) Cm' S hO.std gd A₀ A₁ q₀ q₁ fd hO.gdell hO.A₀s hO.A₁s hO.q₀b hO.q₁b
    hO.L₁ hO.L₂ hO.bdef hO.fl2 hO.fW a₀ b₀ v u (mom1 R₁o v) (S.mom2 θ₀ m 1 R₂co u) Cv hCv
    hO.vbd hO.ubd hO.solv hO.solu hMass.1 hMass.2.1 hMass.2.2.1 hav hMass.2.2.2.1
    hMass.2.2.2.2.1 hbu hTB)


/-- Case III on the original chart, conditional on the weak product energy estimate. -/
theorem local_caseIII_of_weak_product_energy (hEnergy : WeakProductEnergy n) : Thm21III n := by
  intro hn I g hg A hA q hq f hf hfW G H hG hH hvan
  exact caseIII_zero_of_preparation hn prop_spheres union_tube e12_errors E2Codex.lemma_inner
    one_value_rep intermediate_bound mass moments_iii hEnergy (E5.lemma_tests n) linearized_iii
    (setupIII_root hn I g hg A hA q hq f hf hfW G H hG hH hvan)

end LocalCalderon.Thm21.Geom
