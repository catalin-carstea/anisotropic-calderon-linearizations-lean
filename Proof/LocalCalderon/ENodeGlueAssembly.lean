module
public import Proof.LocalCalderon.ENodeGlueDistance
import Mathlib

@[expose] public section
noncomputable section
namespace LocalCalderon.Thm21.Geom
open Set MeasureTheory Filter TopologicalSpace
open scoped ContDiff Topology ENNReal
open LocalCalderon.Thm21
set_option linter.unusedVariables false
variable {n : ℕ}

namespace Collar
variable (C : Collar n)

/-- **Line-up (checked)**: the pointwise conclusion of F2b for a representative `Hr` gives (c)
for any `H' =ᵐ Hr` with the same annulus means. -/
theorem traceC_of_rep {m : ℕ} {s CH : ℝ} {Hr H' : P n → ℂ} {a : E n → ℂ}
    (hpt : ∀ y ∈ C.Y, ∀ x, ENNReal.ofReal (C.z m s y / 2) < C.ed x y →
      C.ed x y < ENNReal.ofReal (3 * C.z m s y) →
      ‖Hr (x, y)‖ₑ ≤ ENNReal.ofReal (CH * C.z m s y ^ (-(n : ℝ))) *
        (‖a y‖ₑ + ENNReal.ofReal (C.r m s y ^ ((n : ℝ) / 2)) * C.M2 m s Hr y ^ (1 / 2 : ℝ)))
    (hae : Hr =ᵐ[volume] H') (hM : ∀ y, C.M2 m s Hr y = C.M2 m s H' y) :
    C.TraceC m s CH H' a := by
  have h1 : ∀ᵐ p ∂(volume.restrict (C.midP m s)),
      ‖Hr p‖ₑ ≤ ENNReal.ofReal (CH * C.z m s p.2 ^ (-(n : ℝ))) *
        (‖a p.2‖ₑ + ENNReal.ofReal (C.r m s p.2 ^ ((n : ℝ) / 2)) * C.M2 m s Hr p.2 ^ (1 / 2 : ℝ)) :=
    (ae_restrict_iff' (C.midP_measurableSet m s)).2
      (ae_of_all _ fun p hp => hpt p.2 hp.1 p.1 hp.2.1 hp.2.2)
  have h2 : Hr =ᵐ[volume.restrict (C.midP m s)] H' := ae_restrict_of_ae hae
  filter_upwards [h1, h2] with p hp hq
  rw [← hq, ← hM]
  exact hp

end Collar

/-- **Line-up (checked)**: E1, E2, E4a and F2b give, for one `s`, the errors, the inner
representation and the bound (c) of `TraceHyp` for the continuation `H'` itself, with
`a = R₁ᵀv / v`. -/
theorem chain_s (hE1 : ErrorsStmt n) (hE2 : InnerStmt n) (hOV : OneValueRepStmt n)
    (hF2b : IntermediateBoundStmt n) (hn : 2 ≤ n) (K : ℕ → ℝ) (Kc : ℝ)
    (θ₀ : ℝ → ℝ) (hθ : IsStep θ₀) :
    ∃ Cc : ℝ, ∃ m₀ : ℕ, ∀ CG Cv : ℝ, 0 < Cv → ∃ CH : ℝ, ∀ m ≥ m₀, ∀ s ∈ Ioc (0 : ℝ) 1,
      ∀ S : Setting n, S.Std K Kc → S.C.GreenBd CG S.G → ∀ v : E n → ℂ, S.C.VBd Cv v →
      ∀ (N : Set (P n)) (H' : P n → ℂ), S.ExtAt m s N H' →
        ∃ R₁ R₂c : P n → ℂ, S.Errors θ₀ m s Cc H' R₁ R₂c ∧ S.Inner θ₀ m s H' R₁ R₂c ∧
          S.C.TraceC m s CH H' (fun y => mom1 R₁ v y / v y) := by
  obtain ⟨Cc, m₁, h1⟩ := hE1 hn K Kc θ₀ hθ
  obtain ⟨m₂, h2⟩ := hE2 hn K Kc θ₀ hθ
  obtain ⟨m₃, h3⟩ := hOV hn K Kc θ₀ hθ
  obtain ⟨m₄, h4⟩ := hF2b hn K
  refine ⟨Cc, m₁ + m₂ + m₃ + m₄, fun CG Cv hCv => ?_⟩
  obtain ⟨CH, h4'⟩ := h4 CG Cv Cc hCv
  refine ⟨CH, fun m hm s hs S hS hG v hv N H' hext => ?_⟩
  obtain ⟨R₁, R₂c, hR⟩ := h1 m (by omega) s hs S hS N H' hext
  have hI := h2 m (by omega) s hs S hS CG hG N H' Cc R₁ R₂c hext hR
  obtain ⟨Hr, hae, hM, hpair, hone⟩ :=
    h3 CG Cv m (by omega) s hs S hS hG v hv N H' Cc R₁ R₂c hext hR hI
  have hsupp : ∀ y ∈ S.C.Y, ∀ w, R₁ (w, y) ≠ 0 →
      ENNReal.ofReal (2 * S.C.r m s y) ≤ S.C.ed w y ∧
        S.C.ed w y ≤ ENNReal.ofReal (3 * S.C.r m s y) :=
    fun y _ w hw => ⟨(hR.1 (w, y) hw).2.2.1, (hR.1 (w, y) hw).2.2.2⟩
  have hpt := h4' m (by omega) s hs S.C hS.bounded Hr S.G R₁ v (fun y => mom1 R₁ v y / v y)
    hG.1 hG.2 hv hsupp hpair hone
  exact ⟨R₁, R₂c, hR, hI, S.C.traceC_of_rep hpt hae hM⟩

/-- **T, case (ii)** (checked): the root from the set-up, D5 + (uniontube), E1–E4a, F2b,
F2 (fixed dilation), E5 and E6. -/
theorem thm21II_of_nodes (hSetup : SetupIIStmt n) (hD5 : PropSpheresStmt n)
    (hUT : UnionTubeStmt n) (hE1 : ErrorsStmt n) (hE2 : InnerStmt n) (hOV : OneValueRepStmt n)
    (hF2b : IntermediateBoundStmt n) (hM : MomentsIIStmt n) (hF2 : PropTraceFixedStmt n)
    (hE5 : TestsStmt n) (hE6 : LinIIStmt n) : Thm21II n := by
  intro hn I g hg hharm C hCs hC2 hCW hdiv G H hG hH hvan
  have hn2 : 2 ≤ n := by omega
  obtain ⟨K, Kc, CG, CF, Cf, CJ, hS⟩ := hSetup hn I g hg hharm C hCs hC2 hCW hdiv G H hG hH hvan
  obtain ⟨θ₀, hθ⟩ := exists_isStep
  obtain ⟨Cc, mc, hch0⟩ := chain_s hE1 hE2 hOV hF2b hn2 K Kc θ₀ hθ
  obtain ⟨CH, hch⟩ := hch0 CG 1 one_pos
  obtain ⟨m₅, h5⟩ := hD5 hn2 K 0
  obtain ⟨m₆, h6⟩ := hF2 hn2 K Kc n 0 (Or.inl ⟨rfl, rfl⟩)
  obtain ⟨m₇, h7⟩ := hE5 hn2 K Kc θ₀ hθ 1 le_rfl 0 (n + 1)
  obtain ⟨m₈, h8⟩ := hE6 hn K Kc
  obtain ⟨m₉, h9⟩ := hM hn2 K Kc θ₀ hθ
  obtain ⟨m, hm⟩ : ∃ m, m = 2 * (mc + m₅ + m₆ + m₇ + m₈ + m₉) := ⟨_, rfl⟩
  have hev : Even m := hm ▸ even_two_mul _
  obtain ⟨S, Cd, hO, -, hback⟩ := hS m
  -- D5 at every `s`, then (uniontube)
  have hsph : ∀ s ∈ Ioc (0 : ℝ) 1, S.ExtendsTo (S.spheres m s) := fun s hs =>
    h5 m (by omega) hev s hs S hO.std.bounded (S.C.metricBound_of_eq hO.geq m s) hO.cone
  obtain ⟨N, H', hU⟩ := hUT hn2 S m hO.std.cstd.Yconn hsph
  obtain ⟨L₁n, L₂n, F₀, DH, D2H, Cprep, hN₁, hN₂, hrest⟩ := hO.rest N H' hU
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
    (S.C.χ_supp.trans interior_subset) subset_rfl H' F₀ DH D2H (Jsum Cd) 0
    ⟨Cprep, fun s hs => by
      obtain ⟨R₁, R₂c, -, -, hc, -, -⟩ := hper s hs
      exact S.C.traceHyp_of_rest (hrest s hs) hc⟩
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

/-- **T, case (iii)** (checked). -/
theorem thm21III_of_nodes (hSetup : SetupIIIStmt n) (hD5 : PropSpheresStmt n)
    (hUT : UnionTubeStmt n) (hE1 : ErrorsStmt n) (hE2 : InnerStmt n) (hOV : OneValueRepStmt n)
    (hF2b : IntermediateBoundStmt n) (hMa : MassStmt n) (hM : MomentsIIIStmt n)
    (hF2 : PropTraceFixedStmt n) (hE5 : TestsStmt n) (hE6 : LinIIIStmt n) : Thm21III n := by
  intro hn I g hg A hA q hq f hf hfW G H hG hH hvan
  obtain ⟨K, Kc, Cf, CJ, Cv, hCv, hS⟩ :=
    hSetup hn I g hg A hA q hq f hf hfW G H hG hH hvan
  obtain ⟨θ₀, hθ⟩ := exists_isStep
  obtain ⟨Cc, mc, hch0⟩ := chain_s hE1 hE2 hOV hF2b hn K Kc θ₀ hθ
  obtain ⟨m₅, h5⟩ := hD5 hn K 0
  obtain ⟨m₆, h6⟩ := hF2 hn K Kc (n - 2 * alphaN n) (1 / 4) (Or.inr ⟨rfl, rfl⟩)
  obtain ⟨m₇, h7⟩ := hE5 hn K Kc θ₀ hθ 0 zero_le_one (1 / 4) 1
  obtain ⟨m₈, h8⟩ := hE6 hn K Kc
  obtain ⟨m₉, h9⟩ := hM hn K Kc θ₀ hθ
  obtain ⟨m₁₀, h10⟩ := hMa hn K Kc θ₀ hθ
  obtain ⟨m, hm⟩ : ∃ m, m = 2 * (mc + m₅ + m₆ + m₇ + m₈ + m₉ + m₁₀) := ⟨_, rfl⟩
  have hev : Even m := hm ▸ even_two_mul _
  -- the dilation, hence `CG`, `CF`, is chosen after `m`
  obtain ⟨CG, CF, S, gd, A₀, A₁, q₀, q₁, fd, v, u, hO, -, hback⟩ := hS m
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
  obtain ⟨L₁n, L₂n, F₀, DH, D2H, Cprep, hN₁, hN₂, hrest⟩ := hO.rest N H' hU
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
  -- F2, fixed dilation, with `a = a₀`
  obtain ⟨Cm, hCm⟩ := h6 m (by omega) hev CF CH S.C hO.std.bounded hO.geq L₁n L₂n hN₁ hN₂
    (tsupport S.C.χ) subset_rfl (S.C.χ_supp.trans interior_subset) H' F₀ DH D2H fd a₀
    ⟨Cprep, fun s hs => by
      obtain ⟨R₁, R₂c, hR, hI, hc⟩ := hper s hs
      refine S.C.traceHyp_of_rest (hrest s hs) (S.C.traceC_congr_a hc ?_ hO.std.cstd.Yfront)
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
  -- E3a at `s = 1` gives the moment identities used by E6
  have hMass := h10 m (by omega) 1 h1 S hO.std N H' Cc R₁o R₂co (S.extAt_of_unionExt hU h1) hRo
    hIo v u hO.vbd.1 hO.ubd.1 hO.solv hO.solu (Or.inr hB0)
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

/-- **T, case (i)** (checked): (scalechoice) at every dilation of a sequence; `s = 0` gives
the conclusion through the set-up, otherwise D5, E1–E4a, F2b, F2 (uniform), E5 contradict E7. -/
theorem thm21I_of_nodes (hSetup : SetupIStmt n) (hD5 : PropSpheresStmt n)
    (hE1 : ErrorsStmt n) (hE2 : InnerStmt n) (hOV : OneValueRepStmt n)
    (hF2b : IntermediateBoundStmt n) (hM : MomentsIStmt n) (hF2 : PropTraceUniformStmt n)
    (hE5 : TestsStmt n) (hE7 : ContactStmt n) : Thm21I n := by
  intro hn I g hg om hω hom1 hom0 b hb hdivb hW Uf Vf hUs hVs hUeq hVeq hUW hVW hRe hU0 hV0
    G H hG hH hvan hbound
  have hn2 : 2 ≤ n := by omega
  obtain ⟨K, Kc, CG, CF, CJ, Cf, C₀, hS⟩ := hSetup hn I g hg om hω hom1 hom0 b hb hdivb hW Uf Vf
    hUs hVs hUeq hVeq hUW hVW hRe hU0 hV0 G H hG hH hvan hbound
  obtain ⟨θ₀, hθ⟩ := exists_isStep
  obtain ⟨Cc, mc, hch0⟩ := chain_s hE1 hE2 hOV hF2b hn2 K Kc θ₀ hθ
  obtain ⟨CH, hch⟩ := hch0 CG 1 one_pos
  obtain ⟨m₅, h5⟩ := hD5 hn2 K C₀
  obtain ⟨m₆, h6⟩ := hF2 hn2 K Kc C₀ CF CH n 0 (Or.inl ⟨rfl, rfl⟩)
  obtain ⟨m₇, h7⟩ := hE5 hn2 K Kc θ₀ hθ 1 le_rfl 0 (n + 1)
  obtain ⟨m₈, h8⟩ := hM hn2 K Kc θ₀ hθ
  obtain ⟨m₉, h9⟩ := hE7 hn K Kc
  obtain ⟨m, hm⟩ : ∃ m, m = 2 * (mc + m₅ + m₆ + m₇ + m₈ + m₉) := ⟨_, rfl⟩
  have hev : Even m := hm ▸ even_two_mul _
  obtain ⟨Fs, Cprep, hO, -, hconv, hback⟩ := hS m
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
    obtain ⟨L₁n, L₂n, F₀, DH, D2H, hN₁, hN₂, hrest⟩ := (hO j).rest (sq j) (hs j) N H' hext
    have hc0 : (Fs j).S.C.TraceC m (sq j) CH H' 0 := (Fs j).S.C.traceC_congr_a hc
      (hm0.mono fun y hy => by simpa using hy) (hO j).std.cstd.Yfront
    have htr := hCm (sq j) (hs j) (Fs j).S.C (hO j).std.bounded hMB L₁n L₂n hN₁ hN₂ (Fs j).S.C.Y
      ((Fs j).S.C.χ_supp.trans interior_subset) subset_rfl H' F₀ DH D2H (Fs j).Jc 0
      ((Fs j).S.C.traceHyp_of_rest hrest hc0)
    exact hCm' (sq j) (hs j) (Fs j).S (hO j).std (hO j).cb2 (hO j).green (Fs j).T (Fs j).Sop
      (Fs j).locOp_T (Fs j).locOp_Sop (Fs j).Vfam (Fs j).Ufam (hO j).jetV (hO j).jetU
      (Or.inl ⟨fun k => (Fs j).Ufam_contDiffOn k, rfl, le_rfl⟩)
      (Fs j).S.C.Y (Fs j).Jc 0 ((Fs j).S.C.χ_supp.trans interior_subset) subset_rfl (hO j).bsize
      N H' R₁ R₂c hext hR hI hmV hmU htr

#print axioms thm21I_of_nodes
#print axioms thm21II_of_nodes
#print axioms thm21III_of_nodes

end LocalCalderon.Thm21.Geom
