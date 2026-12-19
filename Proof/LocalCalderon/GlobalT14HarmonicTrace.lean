module

public import Proof.LocalCalderon.GlobalG10a
public import Proof.LocalCalderon.DirichletFredholm
import Proof.LocalCalderon.GlobalT7FieldKernel
import Proof.LocalCalderon.GlobalT8FieldIdentity
import Proof.LocalCalderon.GlobalT1Orth
import Proof.LocalCalderon.GlobalT1SplitAux
import Mathlib

public section
noncomputable section
namespace LocalCalderon.Global
open Set MeasureTheory Filter FinAtlas
open scoped ContDiff Manifold Topology ENNReal

variable {m : ℕ} {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace (m + 1)) M] [IsManifold (𝓡∂ (m + 1)) ∞ M]
  [MeasurableSpace M] [BorelSpace M] [T2Space M] [CompactSpace M] [ConnectedSpace M]

omit [CompactSpace M] [ConnectedSpace M] in
theorem memLp_atlas_jet (𝒜 : FinAtlas (m + 1) M) {g : Metric (m + 1) M}
    {μ : Measure M} (hμ : MetricVolume g μ) {u : M → ℂ} {Du : Form (m + 1) M}
    (hu : ∀ p : M, LocalL2 (extChartAt (𝓡∂ (m + 1)) p).target (u ∘ (extChartAt (𝓡∂ (m + 1)) p).symm))
    (hDu : ∀ (p : M) (i : Fin (m + 1)), LocalL2 (extChartAt (𝓡∂ (m + 1)) p).target
      (fun y => Du ((extChartAt (𝓡∂ (m + 1)) p).symm y) (frame p y i))) :
    MemLp (𝒜.jet u Du) 2 μ := by
  rw [show 𝒜.jet u Du = fun x => ∑ a, (𝒜.P a).indicator (jetAt (𝒜.pt a) u Du) x from
    funext fun x => (𝒜.sum_indicator_P (fun a => jetAt (𝒜.pt a) u Du) x).symm]
  refine memLp_finsetSum Finset.univ fun a _ => (memLp_indicator_iff_restrict
    (𝒜.measurableSet_P a).nullMeasurableSet).2 ?_
  refine MemLp.mono_measure (Measure.restrict_mono_set _ (𝒜.P_sub_S a)) ?_
  let p := 𝒜.pt a
  let e := extChartAt (𝓡∂ (m + 1)) p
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

/-- Solve the harmonic Dirichlet correction for a prescribed square-integrable jet.
The right hand side is a functional on zero-trace jets. -/
theorem harmonic_trace_correction {g : Metric (m + 1) M} {μ : Measure M}
    (hμ : MetricVolume g μ) (hbM : ((𝓡∂ (m + 1)).boundary M).Nonempty) (𝒜 : FinAtlas (m + 1) M)
    {F : M → ℂ} {DF : Form (m + 1) M} (hF : MemLp (𝒜.jet F DF) 2 μ) :
    ∃ z Dz, H1Zero z Dz ∧
      ∀ v : M → ℂ, ContMDiff (𝓡∂ (m + 1)) 𝓘(ℝ, ℂ) ∞ v →
        EqOn v 0 ((𝓡∂ (m + 1)).boundary M) →
        greenPair g μ 0 0 z Dz v = -greenPair g μ 0 0 F DF v := by
  have := hμ.isFiniteMeasure
  have hA : SmoothForm (0 : Form (m + 1) M) := fun _ _ => contDiffOn_const
  obtain ⟨Λ, hc⟩ := 𝒜.exists_coeffs g hA (MemLp.zero : MemLp (0 : M → ℂ) ⊤ μ)
  let ell : 𝒜.H μ →L[ℂ] ℂ := -(hc.Bt (hF.toLp _)).comp (𝒜.H μ).subtypeL
  obtain ⟨z, Dz, hz, hEq⟩ := laplace_solve_jet_functional 𝒜 hμ hbM ell
  refine ⟨z, Dz, hz, fun v hv hvb => ?_⟩
  let a : testSub m M := ⟨v, hv, hvb⟩
  rw [hEq a]
  change -(hc.Bt (hF.toLp _) (𝒜.ι μ a)) = -greenPair g μ 0 0 F DF v
  congr 1
  rw [hc.Bt_apply, greenPair_eq 𝒜 g]
  apply integral_congr_ae
  filter_upwards [MemLp.coeFn_toLp hF, 𝒜.coeFn_ι μ a] with x hx hy
  rw [hx, hy]

/-- Smooth lifts can be replaced by real harmonic tests with the same boundary values. -/
theorem exists_harmonicTrace {g : Metric (m + 1) M} {μ : Measure M}
    (hμ : MetricVolume g μ) {Γ : Set M} (hΓ : Patch (m + 1) Γ) {f : M → ℝ}
    (hf : ContMDiff (𝓡∂ (m + 1)) 𝓘(ℝ, ℝ) ∞ f) (hfs : Supported (n := m + 1) Γ f) :
    ∃ u, HarmonicTest g μ Γ u ∧ EqOn u f ((𝓡∂ (m + 1)).boundary M) := by
  have hb := hΓ.1.mono hΓ.2.1
  obtain ⟨z, hz, -⟩ := exists_laplaceSol (m + 1) M hμ hb
    (contMDiff_model_lap g hf).neg
  have hb' : EqOn (f - z) f ((𝓡∂ (m + 1)).boundary M) := fun x hx => by simp [hz.2.1 hx]
  refine ⟨f - z, ⟨hf.sub hz.1, ?_, ?_⟩, hb'⟩
  · have heq : (fun x : ((𝓡∂ (m + 1)).boundary M) => (f - z) x) =
        fun x : ((𝓡∂ (m + 1)).boundary M) => f x := funext fun x => hb' x.2
    unfold Supported
    rw [heq]
    exact hfs
  · intro v hv hvb
    have hgsub (x : M) :
        g.inner x (grad g (f - z) x) (grad g v x) =
          g.inner x (grad g f x) (grad g v x) - g.inner x (grad g z x) (grad g v x) := by
      have hsub (w : TangentSpace (𝓡∂ (m + 1)) x) :
          (show ℝ from mfderiv (𝓡∂ (m + 1)) 𝓘(ℝ, ℝ) (f - z) x w) =
            (show ℝ from mfderiv (𝓡∂ (m + 1)) 𝓘(ℝ, ℝ) f x w) -
            (show ℝ from mfderiv (𝓡∂ (m + 1)) 𝓘(ℝ, ℝ) z x w) := by
        rw [mfderiv_sub (hf.mdifferentiableAt (by simp)) (hz.1.mdifferentiableAt (by simp))]
        rfl
      simp only [← T1.sum_eq_inner, hsub]
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.sum_sub_distrib]
      have hor (a b c d : ℝ) : a * (b - c) * d = a * b * d - a * c * d := by ring
      exact Finset.sum_congr rfl fun j _ => hor _ _ _ _
    have he : ∫ x, g.inner x (grad g f x) (grad g v x) ∂μ =
        ∫ x, -T6.lap g f x * v x ∂μ := by
      simp only [neg_mul, integral_neg]
      have h := congrArg Neg.neg (T6.green_bdry_zero g hμ hv hf hvb)
      simpa only [neg_neg, mul_comm, g.symm _ (grad g v _) (grad g f _)] using h.symm
    simp_rw [hgsub]
    rw [integral_sub (T5.integrable_innerGrad hμ hf hv) (T5.integrable_innerGrad hμ hz.1 hv),
      he, hz.2.2 v hv hvb, sub_self]

/-- A harmonic correction of a lift with zero Green pairings against harmonic
observations also has zero Green pairings against arbitrary smooth real lifts
supported on the observation patch. -/
theorem harmonic_trace_zero_flux {g : Metric (m + 1) M} {μ : Measure M}
    (hμ : MetricVolume g μ) {Γ : Set M} (hΓ : Patch (m + 1) Γ)
    {F z : M → ℂ} {DF Dz : Form (m + 1) M} (hz : H1Zero z Dz)
    (hcorrect : ∀ v : M → ℂ, ContMDiff (𝓡∂ (m + 1)) 𝓘(ℝ, ℂ) ∞ v →
      EqOn v 0 ((𝓡∂ (m + 1)).boundary M) →
      greenPair g μ 0 0 z Dz v = -greenPair g μ 0 0 F DF v)
    (hobs : ∀ v : M → ℝ, HarmonicTest g μ Γ v → ∫ x, dPair g DF v x ∂μ = 0)
    {v : M → ℝ} (hv : ContMDiff (𝓡∂ (m + 1)) 𝓘(ℝ, ℝ) ∞ v)
    (hvs : Supported (n := m + 1) Γ v)
    (hDF : ∀ (p : M) (i : Fin (m + 1)), LocalL2 (extChartAt (𝓡∂ (m + 1)) p).target
      (fun y => DF ((extChartAt (𝓡∂ (m + 1)) p).symm y) (frame p y i))) :
    ∫ x, dPair g (DF + Dz) v x ∂μ = 0 := by
  obtain ⟨a, ha, hae⟩ := exists_harmonicTrace hμ hΓ hv hvs
  have hdza := harmonic_orth (m + 1) M hμ ha hz
  have hs := hv.sub ha.1
  have hsc := Complex.ofRealCLM.contDiff.contMDiff.comp hs
  have hsz : EqOn (fun x => ((v - a) x : ℂ)) 0 ((𝓡∂ (m + 1)).boundary M) := by
    intro x hx
    simp [hae hx]
  have hc := hcorrect (fun x => ((v - a) x : ℂ)) hsc hsz
  have hsr : ContMDiff (𝓡∂ (m + 1)) 𝓘(ℝ, ℝ) ∞ (v - a) := hs
  rw [greenPair_laplace_real g μ z Dz hsr, greenPair_laplace_real g μ F DF hsr] at hc
  have hdZ (p : M) (i : Fin (m + 1)) := (hz p).2.1 i |>.1
  have := hμ.isFiniteMeasure
  have hInt (D : Form (m + 1) M)
      (hD : ∀ (p : M) (i : Fin (m + 1)), LocalL2 (extChartAt (𝓡∂ (m + 1)) p).target
        (fun y => D ((extChartAt (𝓡∂ (m + 1)) p).symm y) (frame p y i)))
      (f : M → ℝ) (hf : ContMDiff (𝓡∂ (m + 1)) 𝓘(ℝ, ℝ) ∞ f) :
      Integrable (fun x => dPair g D f x) μ :=
    (hμ.memLp_two_of_localL2 fun p => T1Form.localL2_dPair g hf p (hD p)).integrable (by norm_num)
  have hsub (D : Form (m + 1) M) (x : M) :
      dPair g D (v - a) x = dPair g D v x - dPair g D a x := by
    have hmf (w : TangentSpace (𝓡∂ (m + 1)) x) :
        (show ℝ from mfderiv (𝓡∂ (m + 1)) 𝓘(ℝ, ℝ) (v - a) x w) =
          (show ℝ from mfderiv (𝓡∂ (m + 1)) 𝓘(ℝ, ℝ) v x w) -
          (show ℝ from mfderiv (𝓡∂ (m + 1)) 𝓘(ℝ, ℝ) a x w) := by
      rw [mfderiv_sub (hv.mdifferentiableAt (by simp)) (ha.1.mdifferentiableAt (by simp))]
      rfl
    simp only [dPair, hmf]
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_sub_distrib]
    have hor (A : ℂ) (b c : ℝ) : A * ((b - c : ℝ) : ℂ) = A * (b : ℂ) - A * (c : ℂ) := by
      push_cast
      ring
    exact Finset.sum_congr rfl fun j _ => hor _ _ _
  have hadd (x : M) : dPair g (DF + Dz) v x = dPair g DF v x + dPair g Dz v x := by
    simp only [dPair, Pi.add_apply]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_add_distrib]
    have hor (A b c d : ℂ) : A * (b + c) * d = A * b * d + A * c * d := by ring
    exact Finset.sum_congr rfl fun j _ => hor _ _ _ _
  simp_rw [hsub] at hc
  rw [integral_sub (hInt Dz hdZ v hv) (hInt Dz hdZ a ha.1),
    integral_sub (hInt DF hDF v hv) (hInt DF hDF a ha.1), hdza, hobs a ha, sub_zero, sub_zero] at hc
  simp_rw [hadd]
  rw [integral_add (hInt DF hDF v hv) (hInt Dz hdZ v hv), hc, add_neg_cancel]

omit [ConnectedSpace M] in
/-- The complex Green equation follows by testing real and imaginary parts. -/
theorem greenPair_zero_of_real {g : Metric (m + 1) M} {μ : Measure M}
    (hμ : MetricVolume g μ) {Γ : Set M} {w : M → ℂ} {Dw : Form (m + 1) M}
    (hw : ∀ p : M, LocalL2 (extChartAt (𝓡∂ (m + 1)) p).target (w ∘ (extChartAt (𝓡∂ (m + 1)) p).symm))
    (hDw : ∀ (p : M) (i : Fin (m + 1)), LocalL2 (extChartAt (𝓡∂ (m + 1)) p).target
      (fun y => Dw ((extChartAt (𝓡∂ (m + 1)) p).symm y) (frame p y i)))
    (h : ∀ b : M → ℝ, ContMDiff (𝓡∂ (m + 1)) 𝓘(ℝ, ℝ) ∞ b →
      Supported (n := m + 1) Γ b → ∫ x, dPair g Dw b x ∂μ = 0)
    {v : M → ℂ} (hv : TestTrace (m + 1) Γ v) : greenPair g μ 0 0 w Dw v = 0 := by
  have := hμ.isFiniteMeasure
  obtain ⟨a⟩ := exists_finAtlas (n := m + 1) (M := M)
  have hA : SmoothForm (0 : Form (m + 1) M) := fun _ _ => contDiffOn_const
  obtain ⟨Λ, hc⟩ := a.exists_coeffs g hA (MemLp.zero : MemLp (0 : M → ℂ) ⊤ μ)
  let j := (memLp_atlas_jet a hμ hw hDw).toLp (a.jet w Dw)
  have hj : (j : M → Jet (m + 1)) =ᵐ[μ] a.jet w Dw :=
    MemLp.coeFn_toLp (memLp_atlas_jet a hμ hw hDw)
  let r : M → ℝ := fun x => (v x).re
  let i : M → ℝ := fun x => (v x).im
  have hr : ContMDiff (𝓡∂ (m + 1)) 𝓘(ℝ, ℝ) ∞ r := Complex.reCLM.contDiff.contMDiff.comp hv.1
  have hi : ContMDiff (𝓡∂ (m + 1)) 𝓘(ℝ, ℝ) ∞ i := Complex.imCLM.contDiff.contMDiff.comp hv.1
  have hrs : Supported (n := m + 1) Γ r := by
    refine (closure_mono ?_).trans hv.2
    intro x hx hz
    exact hx (show (v x).re = 0 by rw [show v x = 0 from hz]; rfl)
  have his : Supported (n := m + 1) Γ i := by
    refine (closure_mono ?_).trans hv.2
    intro x hx hz
    exact hx (show (v x).im = 0 by rw [show v x = 0 from hz]; rfl)
  let rc : M → ℂ := fun x => r x
  let ic : M → ℂ := fun x => i x
  have hrc : ContMDiff (𝓡∂ (m + 1)) 𝓘(ℝ, ℂ) ∞ rc := Complex.ofRealCLM.contDiff.contMDiff.comp hr
  have hic : ContMDiff (𝓡∂ (m + 1)) 𝓘(ℝ, ℂ) ∞ ic := Complex.ofRealCLM.contDiff.contMDiff.comp hi
  have hE (b : M → ℂ) (hb : ContMDiff (𝓡∂ (m + 1)) 𝓘(ℝ, ℂ) ∞ b) :
      greenPair g μ 0 0 w Dw b = hc.Bt j ((a.memLp_jet (μ := μ) hb).toLp _) := by
    rw [greenPair_eq a g, hc.Bt_apply]
    exact integral_congr_ae (by
      filter_upwards [hj, MemLp.coeFn_toLp (a.memLp_jet (μ := μ) hb)] with x hx hy
      rw [hx, hy])
  have hvr : v = rc + Complex.I • ic := by
    funext x
    change v x = (r x : ℂ) + Complex.I * (i x : ℂ)
    exact ((Complex.re_add_im (v x)).symm).trans (congrArg _ (mul_comm _ _))
  have he (x : M) : a.jet v (dform v) x =
      a.jet rc (dform rc) x + Complex.I • a.jet ic (dform ic) x := by
    conv_lhs => rw [hvr]
    rw [a.jet_add hrc (by exact ((Complex.I • ContinuousLinearMap.id ℝ ℂ).contDiff.contMDiff.comp hic)), a.jet_smul hic]
  have hLp : (a.memLp_jet (μ := μ) hv.1).toLp _ =
      (a.memLp_jet (μ := μ) hrc).toLp _ + Complex.I • (a.memLp_jet (μ := μ) hic).toLp _ := by
    rw [← MemLp.toLp_const_smul, ← MemLp.toLp_add]
    exact MemLp.toLp_congr _ _ (Eventually.of_forall he)
  rw [hE v hv.1, hLp, map_add, map_smul, ← hE rc hrc, ← hE ic hic]
  change greenPair g μ 0 0 w Dw (fun x => (r x : ℂ)) +
      Complex.I • greenPair g μ 0 0 w Dw (fun x => (i x : ℂ)) = 0
  rw [greenPair_laplace_real g μ w Dw hr, greenPair_laplace_real g μ w Dw hi, h r hr hrs, h i hi his]
  simp

end LocalCalderon.Global
